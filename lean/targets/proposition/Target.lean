import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open MvPolynomial

def edgeCount {n m : ℕ} (H : Fin m → Finset (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e => H e ⊆ S).card

noncomputable def density {n m : ℕ} [NeZero n] (H : Fin m → Finset (Fin n)) : ℚ :=
  (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty).sup'
    (by refine ⟨Finset.univ, ?_⟩; simp) (fun S : Finset (Fin n) =>
    (edgeCount H S : ℚ) / (S.card : ℚ))

def ATAtMost {K : Type*} [CommSemiring K] {n : ℕ} (p : MvPolynomial (Fin n) K) (k : ℕ) : Prop :=
  ∃ d : Fin n →₀ ℕ, p.coeff d ≠ 0 ∧ (d.sum fun _ e => e) = p.totalDegree ∧ ∀ i, d i < k

noncomputable def edgePolynomial {K : Type*} [CommSemiring K] {n m : ℕ}
    (H : Fin m → Finset (Fin n)) (a : Fin m → Fin n → K) : MvPolynomial (Fin n) K :=
  ∏ e, ∑ v ∈ H e, C (a e v) * X v

/-- Anholcer et al., arXiv:2501.00157v2, Conjecture 4, p. 4. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] (n m : ℕ) [NeZero n]
    (H : Fin m → Finset (Fin n)) (a : Fin m → Fin n → K),
    (∀ e, 2 ≤ (H e).card) → (∀ e v, v ∈ H e → a e v ≠ 0) →
    ATAtMost (edgePolynomial H a) (2 * ⌈density H⌉₊ + 1)
