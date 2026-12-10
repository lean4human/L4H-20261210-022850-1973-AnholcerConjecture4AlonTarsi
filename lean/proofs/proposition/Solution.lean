import Target

/-!
Counterexample to Anholcer et al., Conjecture 4.

Take the field `ZMod 3`, three vertices and three occurrences of the edge
`{0, 1, 2}`, with every incident coefficient equal to `1`. The hypergraph
polynomial is `(X 0 + X 1 + X 2) ^ 3`, which equals `X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3`
in characteristic three. Every monomial with a nonzero coefficient has an
exponent equal to `3`. The induced edge density is `1`, so the conjectured bound
would need a monomial with all exponents below `2 * 1 + 1 = 3`.
-/

open MvPolynomial

/-- Every vertex set of the counterexample induces at most as many edges as it has vertices. -/
theorem anholcer_cex_edgeCount_le (S : Finset (Fin 3)) :
    edgeCount (fun _ : Fin 3 => (Finset.univ : Finset (Fin 3))) S ≤ S.card := by
  by_cases hS : (Finset.univ : Finset (Fin 3)) ⊆ S
  · have hSu : S = Finset.univ := Finset.eq_univ_of_forall fun x => hS (Finset.mem_univ x)
    subst hSu
    unfold edgeCount
    exact Finset.card_filter_le _ _
  · have h0 : edgeCount (fun _ : Fin 3 => (Finset.univ : Finset (Fin 3))) S = 0 := by
      unfold edgeCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      exact hS
    omega

/-- The induced edge density of the counterexample is at most one. -/
theorem anholcer_cex_density_le_one :
    density (fun _ : Fin 3 => (Finset.univ : Finset (Fin 3))) ≤ 1 := by
  unfold density
  refine Finset.sup'_le _ _ ?_
  intro S hS
  have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast hne.card_pos
  rw [div_le_one hpos]
  exact_mod_cast anholcer_cex_edgeCount_le S

/-- In characteristic three the hypergraph polynomial is a sum of cubes. -/
theorem anholcer_cex_poly :
    edgePolynomial (fun _ : Fin 3 => (Finset.univ : Finset (Fin 3))) (fun _ _ => (1 : ZMod 3)) =
      ∑ v : Fin 3, (X v : MvPolynomial (Fin 3) (ZMod 3)) ^ 3 := by
  unfold edgePolynomial
  simp only [map_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact sum_pow_char 3 Finset.univ _

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨d, hd, -, hlt⟩ := h (ZMod 3) 3 3 (fun _ => Finset.univ) (fun _ _ => 1)
    (fun _ => by decide) (fun _ _ _ => one_ne_zero)
  rw [anholcer_cex_poly, MvPolynomial.coeff_sum] at hd
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.coeff_X_pow] at hv
  have hdv : d v = 3 := by
    by_cases hsv : Finsupp.single v 3 = d
    · rw [← hsv]
      simp
    · simp [hsv] at hv
  have hc : ⌈density (fun _ : Fin 3 => (Finset.univ : Finset (Fin 3)))⌉₊ ≤ 1 :=
    Nat.ceil_le.mpr (by exact_mod_cast anholcer_cex_density_le_one)
  have hv3 := hlt v
  omega
