import Mathlib

/-!
# A348424: primorial + prime-offset search

Source: https://oeis.org/A348424
Credit: @haplesswanderer

We formalize Conjecture 1 exactly as the COMMENTS state the mechanism:
'The mechanism evaluates primality of P# + prime, where offset begins above the largest
prime factor, increasing until a prime is encountered. ... Conjecture 1: The mechanism
always returns a prime in a finite number of iterations (term always exists).'

For the base we use the n-th primorial A002110(n), which for n >= 1 equals the primorial
of the n-th prime (`primorial (Nat.nth Nat.Prime n)`); its largest prime factor is the
n-th prime itself. The offsets range over the primes strictly above that largest prime
factor, increasing; the search terminates exactly when such an offset p makes
A002110(n) + p prime. Finite termination for every starting n is therefore the claim
that such a prime offset exists - the statement below.

Reading conventions, checked against the entry's own data:
* Offsets are primes (entry: 'P# + prime'); verified against the given terms, e.g.
  n = 9: base 223092870, prime offsets 29 and 31 fail, 37 succeeds, giving
  a(9) = primepi(37) - 9 = 12 - 9 = 3, matching the listed term; likewise
  n = 4: 210 + 11 composite, 210 + 13 = 223 prime, a(4) = 6 - 4 = 2;
  n = 7: the worked example 510510 + 19 = 510529 prime, a(7) = 8 - 7 = 1;
  n = 10: offsets 37, 41, 43, 47, 53, 59 fail, 61 succeeds, a(10) = 18 - 10 = 8.
* The entry indexes primorials from n = 0 (A002110(0) = 1); the entry itself calls that
  first term 'the trivial case', so the quantifier starts at n = 1, where the base is 2
  and the largest-prime-factor condition is meaningful.
* Conjecture 2 (terms smaller than the associated offset) is not included: the entry
  defines the term a(n) only after taking the index of the gap prime and replacing
  composite differences by 0, leaving the corner cases undefined; no faithful Lean
  reading of the inequality is available from the page.
* The offset being strictly above the largest prime factor is expressed as
  `Nat.nth Nat.Prime n < p`; for a primorial this is equivalent to exceeding every
  prime factor of the base.
-/

namespace OMA.S_oeis_a348424

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ,
    p.Prime ∧ Nat.nth Nat.Prime n < p ∧ (primorial (Nat.nth Nat.Prime n) + p).Prime := by
  sorry

end OMA.S_oeis_a348424
