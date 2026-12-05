#!/usr/bin/env python3
"""Deterministic witness gallery. Stdlib only; > denotes a physical run boundary."""
from fractions import Fraction as F
import itertools
import json

def bits(schedule, deadline):
    return ''.join(str(int(t <= deadline)) for t in schedule)

def single(p, m, D, plus_on_a):
    return bits((p,m) if plus_on_a else (m,p), D)

def swap(p, m, a, b, D, shift=0):
    assert min(p, m, a, b, D, p+shift, m+shift) >= 0
    return bits((p+a,m+b),D)+'>'+bits((m+shift+a,p+shift+b),D)

def run():
    x,y,D=F(1,8),F(3,8),F(1,4)
    flags=[single(x,y,D,True),single(y,x,D,False),single(y,x,D,True)]
    assert flags==['10','10','01']
    swaps=[swap(1,2,2,0,d) for d in range(1,5)]
    assert swaps==['00>01','01>01','11>01','11>11']
    assert swap(2,1,2,0,2)==swaps[1]
    sharp=[swap(p,m,0,2,1,2) for p,m in [(1,2),(1,0)]]
    assert sharp==['10>00']*2
    # Equality at eps = G. Independent sample checks the direction of every changed vote.
    checked=0
    for g in range(1,4):
        for x,s,a,b,D in itertools.product(range(4),range(-g,g+1),range(4),range(4),range(7)):
            if x+s<0: continue
            for plus_first in (True,False):
                p,m=(x,x+g) if plus_first else (x+g,x)
                r1,r2=swap(p,m,a,b,D,s).split('>')
                for i in (0,1):
                    if r1[i]!=r2[i]:
                        vote = r1[i]=='1' if i==0 else r2[i]=='1'
                        assert vote==plus_first
                        checked+=1
    # Decorated readout starts at zero. These four rows demonstrate the local
    # representation; replay the pinned native producer to authenticate F and c.
    v=b=0
    rows=[]
    for n in range(5):
        phase=v+2*b
        assert phase==n%4
        rows.append({'n':n,'receiver_sender':[b,v],'phase':phase})
        v,b=1-v,b^v
    assert rows[2]['receiver_sender'][0]==rows[3]['receiver_sender'][0]
    assert rows[0]['receiver_sender']==rows[4]['receiver_sender']
    return {'inputs':'Illustrative schedules, integer ticks except exact single-run fractions; no samples',
            'single_deadline':'1/4','single_flags':flags,'swap_deadlines_1_through_4':swaps,
            'minimal_above_margin_collision':sharp,'checked_changes_at_equality':checked,
            'prepared_clock':rows,
            'one_event_scale_1_and_2':{'unchanged_ports':rows[1]['receiver_sender'],'different_labels':[1,2]}}
if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
