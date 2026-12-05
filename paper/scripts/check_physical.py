"""Illustrative SI scales in the text; floating results, no empirical data."""
import math
import json

def check():
    G, c, M, J, r = 6.67430e-11, 299792458., 2e30, 1e41, 1e7
    f = 1 - 2*G*M/(c*c*r)
    y = -8*math.pi*G*J/(c**4*r*math.sqrt(f))
    k = y*c/(4*math.pi*r)
    omega = c/r*math.sqrt(f)*k/math.hypot(1,k)
    twin = 4*math.pi*r*r*omega/(c*c*math.sqrt(f-(r*omega/c)**2))
    assert math.isclose(twin,y,rel_tol=1e-14,abs_tol=0)
    return dict(model="prescribed examples, rounded IEEE binary64",
                inputs={"G_SI": G,"c_m_s":c,"M_kg":M,"J_kg_m2_s":J,"r_m":r},
                kerr_delay_s=y,schwarzschild_omega_rad_s=omega,
                schwarzschild_delay_s=twin)
if __name__ == "__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
