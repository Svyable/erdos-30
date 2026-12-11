#!/usr/bin/env python3
"""Exact finite regression for the tent autocorrelation and uniform envelope."""
from fractions import Fraction

checks = 0
envelopes = 0
for T in range(1, 97):
    def tent(j):
        return max(0, T-abs(j))
    J = sum(tent(j)**2 for j in range(-T,T+1))
    assert 3*J == T*(2*T*T+1)
    for h in range(0, 2*T+3):
        L = sum(tent(j)*tent(j+h) for j in range(-T,T+1))
        D = J-L
        assert D >= 0
        if h <= T:
            assert 2*D == 2*T*h*h - h*(h*h-1), (T,h)
            checks += 1
        if 2*h <= T:
            assert 16*D <= 3*T**3+4*T
        if h >= T and T >= 2:
            assert 4*D <= 3*T**3
        for Q in range(1,T//6+1):
            assert 72*Q**3*D <= (72*Q**3-9*Q**2)*h*h*T + T**3, (T,h,Q)
            envelopes += 1
for Q in range(1,1001):
    p=Fraction(1,Q)
    M=Fraction(1,12)+p/400
    assert (1-p/8)*M <= Fraction(1,12)-19*p/2400
    assert Fraction(7,3600)*Fraction(6,5)*p >= p/500
print(f"PASS exact identity: {checks} cases; envelope: {envelopes} cases; scalar constants Q=1..1000")

assert Fraction(41,96)+Fraction(7,24*10**2) <= Fraction(43,100)
assert Fraction(501,1000)+2*Fraction(51,100)*Fraction(43,100) == Fraction(2349,2500)
assert Fraction(2349,2500) < Fraction(47,50)
print("PASS initial-window count constants")
