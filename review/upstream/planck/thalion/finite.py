"""Exact finite Thalion model, implemented with Python's standard library.

The receipt address is ``(v, t)``: a visible bit and a retained bit.  The
permitted local actions form the eight-element group D8.  A registered frame
contains an ordered receiver and adjacent marker; its payload bit is invariant
when sender and frame are transported together.

The integer flux square is a formal representation of this finite action.
This module does not load native coupling matrices, select a native product
preparation, or certify a physical model.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Sequence, TypeAlias


def _bit(value: int, name: str) -> None:
    if type(value) is not int or value not in (0, 1):
        raise ValueError(f"{name} must be the integer 0 or 1")


@dataclass(frozen=True, order=True)
class State:
    """One receipt address; bits must be integers 0 or 1."""

    v: int
    t: int

    def __post_init__(self) -> None:
        _bit(self.v, "v")
        _bit(self.t, "t")

    @property
    def phase(self) -> int:
        """Quarter-turn index in the cycle 00, 10, 01, 11."""
        return self.v + 2 * self.t

    @classmethod
    def from_phase(cls, phase: int) -> State:
        """Construct an address from an integer, reduced modulo four."""
        if type(phase) is not int:
            raise ValueError("phase must be an integer")
        phase %= 4
        return cls(phase % 2, phase // 2)

    def as_tuple(self) -> tuple[int, int]:
        return self.v, self.t

    def __str__(self) -> str:
        return f"{self.v}{self.t}"


STATES: tuple[State, ...] = tuple(State.from_phase(k) for k in range(4))


def r(state: State) -> State:
    """Quarter-turn: (v, t) -> (v XOR 1, t XOR v)."""
    return State(state.v ^ 1, state.t ^ state.v)


def j(state: State) -> State:
    """Reflection: (v, t) -> (v, t XOR v)."""
    return State(state.v, state.t ^ state.v)


def a(state: State) -> State:
    """Half-turn r squared: retain v and toggle t."""
    return State(state.v, state.t ^ 1)


@dataclass(frozen=True)
class D8Action:
    """The action r^k j^epsilon, with the rightmost factor applied first.

    Integer k is normalized modulo four.  Epsilon must be integer 0 or 1.
    ``g.compose(h)`` means apply h first, then g.
    """

    k: int = 0
    epsilon: int = 0

    def __post_init__(self) -> None:
        if type(self.k) is not int:
            raise ValueError("k must be an integer")
        _bit(self.epsilon, "epsilon")
        object.__setattr__(self, "k", self.k % 4)

    @property
    def name(self) -> str:
        rotation = ("", "r", "r^2", "r^3")[self.k]
        return rotation + ("j" if self.epsilon else "") or "e"

    def apply(self, state: State) -> State:
        phase = -state.phase if self.epsilon else state.phase
        return State.from_phase(phase + self.k)

    def __call__(self, state: State) -> State:
        return self.apply(state)

    def compose(self, other: D8Action) -> D8Action:
        direction = -1 if self.epsilon else 1
        return D8Action(self.k + direction * other.k,
                        self.epsilon ^ other.epsilon)

    def inverse(self) -> D8Action:
        return D8Action(self.k if self.epsilon else -self.k, self.epsilon)


ACTIONS: tuple[D8Action, ...] = tuple(
    D8Action(k, epsilon) for epsilon in (0, 1) for k in range(4)
)
IDENTITY = D8Action()
R = D8Action(1, 0)
J = D8Action(0, 1)
A = D8Action(2, 0)


def observe(state: State) -> int:
    """Return the fixed visible readout; it does not reveal the retained bit."""
    return state.v


def complete(state: State) -> tuple[int, int]:
    """Return (visible, retained), a state completion rather than an event log."""
    return state.as_tuple()


def restore(visible: int, retained: int) -> State:
    """Reconstruct a receipt address from its two completed coordinates."""
    return State(visible, retained)


def evolve(state: State, inputs: Iterable[D8Action]) -> tuple[State, ...]:
    """Return the initial state followed by every post-update state."""
    states = [state]
    for action in inputs:
        state = action.apply(state)
        states.append(state)
    return tuple(states)


def visible_trace(state: State, inputs: Iterable[D8Action]) -> tuple[int, ...]:
    """Include the initial observation, followed by post-update observations.

    Every action r^k j^epsilon updates v to v XOR (k mod 2).  Consequently
    states with the same v have identical traces for any common input word.
    """
    return tuple(observe(item) for item in evolve(state, inputs))


def xor_couple(sender: State, receiver: State) -> tuple[State, State]:
    """Reversible toy interface: toggle receiver.v by sender.t.

    This declares access to the sender's retained bit.  It is an additional
    joint interface, not a consequence of the local visible-only observer.
    Applying this same map twice returns both original states.
    """
    return sender, State(receiver.v ^ sender.t, receiver.t)


def is_adjacent(left: State, right: State) -> bool:
    """Addresses are adjacent exactly when their visible bits differ."""
    return left.v != right.v


adjacent_pair = is_adjacent


@dataclass(frozen=True)
class Frame:
    """An ordered receiver and adjacent marker, transported together."""

    receiver: State
    marker: State

    def __post_init__(self) -> None:
        if not isinstance(self.receiver, State) or not isinstance(self.marker, State):
            raise ValueError("a frame requires two State objects")
        if not is_adjacent(self.receiver, self.marker):
            raise ValueError("receiver and marker must be adjacent")


BASE_FRAME = Frame(State(1, 0), State(0, 0))
FRAMES: tuple[Frame, ...] = tuple(
    Frame(receiver, marker)
    for receiver in STATES
    for marker in STATES
    if is_adjacent(receiver, marker)
)


def act_frame(action: D8Action, frame: Frame) -> Frame:
    """Transport both registered frame addresses with the same action."""
    return Frame(action(frame.receiver), action(frame.marker))


def frame_transport(frame: Frame) -> D8Action:
    """Return the unique action carrying BASE_FRAME to frame."""
    matches = tuple(g for g in ACTIONS if act_frame(g, BASE_FRAME) == frame)
    if len(matches) != 1:
        raise ValueError("frame does not have a unique transport")
    return matches[0]


def admissible_payloads(frame: Frame) -> tuple[State, State]:
    """Return the marker and its opposite, in payload-bit order 0, 1."""
    return frame.marker, a(frame.marker)


def payload_bit(sender: State, frame: Frame) -> int:
    """Registered controller beta: 0 at the marker, 1 at its opposite.

    Other sender addresses are outside this controller's declared domain.
    Transporting sender, receiver, and marker together preserves the bit.
    No invariant control is being inferred from two unregistered addresses.
    """
    if sender == frame.marker:
        return 0
    if sender == a(frame.marker):
        return 1
    raise ValueError("sender must be the frame marker or its opposite")


beta = payload_bit


def payload_sign(sender: State, frame: Frame) -> int:
    """Return +1 or -1 according to the registered payload bit."""
    return 1 - 2 * payload_bit(sender, frame)


def act_triple(action: D8Action, sender: State, frame: Frame) -> tuple[State, Frame]:
    """Transport a valid payload and its frame diagonally."""
    payload_bit(sender, frame)
    return action(sender), act_frame(action, frame)


REGISTERED_TRIPLES: tuple[tuple[State, Frame], ...] = tuple(
    (sender, frame) for frame in FRAMES for sender in admissible_payloads(frame)
)

Flux: TypeAlias = tuple[int, int]
FLUX_POINTS: tuple[Flux, ...] = ((1, 0), (0, 1), (-1, 0), (0, -1))


def _flux_pair(flux: Sequence[int]) -> Flux:
    if not isinstance(flux, (tuple, list)) or len(flux) != 2:
        raise ValueError("flux must contain two integer coordinates")
    if any(type(value) is not int for value in flux):
        raise ValueError("flux coordinates must be integers")
    return flux[0], flux[1]


def flux_encode(state: State) -> Flux:
    """Formal square code: 00 east, 10 north, 01 west, 11 south.

    This is an exact integer model, not an evaluated native coupling matrix.
    """
    return FLUX_POINTS[state.phase]


def flux_decode(flux: Sequence[int]) -> State:
    """Decode only the four declared compass points; reject all other inputs."""
    point = _flux_pair(flux)
    if point not in FLUX_POINTS:
        raise ValueError("flux is outside the four-point code")
    return State.from_phase(FLUX_POINTS.index(point))


def flux_r(flux: Sequence[int]) -> Flux:
    """Counterclockwise rotation (-d, c), matching r on receipt addresses."""
    c, d = _flux_pair(flux)
    return -d, c


def flux_j(flux: Sequence[int]) -> Flux:
    """Reflection (c, -d), matching j on receipt addresses."""
    c, d = _flux_pair(flux)
    return c, -d


def flux_q(flux: Sequence[int]) -> Flux:
    """Earlier paired law Q(c,d)=(d,-c); inverse of this model's flux_r."""
    c, d = _flux_pair(flux)
    return d, -c
