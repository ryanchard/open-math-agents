import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1

-- Step opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1.H1: hypothesis H1 of reduction opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1
-- Credit: @ryanchard

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

lemma opgH1_discrete (M : Type) [TopologicalSpace M] [ChartedSpace (Euclidean 0) M] :
    DiscreteTopology M := by
  rw [discreteTopology_iff_singleton_mem_nhds]
  intro x
  apply Filter.mem_of_superset (chart_source_mem_nhds (Euclidean 0) x)
  intro y hy
  have hx := mem_chart_source (Euclidean 0) x
  exact (chartAt (Euclidean 0) x).injOn hy hx (Subsingleton.elim _ _)

lemma opgH1_periodic (M : Type) [TopologicalSpace M] [ChartedSpace (Euclidean 0) M]
    [CompactSpace M] (r : ℕ∞) (f : Diffeomorph (𝓡 0) (𝓡 0) M M r) (p : M) :
    ∃ n : ℕ, 0 < n ∧ ((f : M → M)^[n]) p = p := by
  have := opgH1_discrete M
  have : Finite M := finite_of_compact_of_discrete
  refine ⟨orderOf f.toEquiv, orderOf_pos _, ?_⟩
  have h1 : ((f : M → M)^[orderOf f.toEquiv]) = ⇑(f.toEquiv ^ orderOf f.toEquiv) := by
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  rw [h1, pow_orderOf_eq_one]
  rfl

theorem OMA.solution : OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1.H1 := by
  intro h d M _ _ _ _ _ _ r hr f p hnw o m ho s t K hK ε hε
  by_cases hper : ∃ n : ℕ, 0 < n ∧ ((f : M → M)^[n]) p = p
  · refine ⟨f, hper, fun i => ⟨(hK i).2, ?_⟩⟩
    intro l _ z _
    simpa using hε
  · push_neg at hper
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      exfalso
      obtain ⟨n, hn, hfix⟩ := opgH1_periodic M r f p
      exact hper n hn hfix
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have ho' : ((max o 1 : ℕ) : ℕ∞) ≤ r := by
      rcases (by omega : max o 1 = o ∨ max o 1 = 1) with hm | hm
      · rw [hm]
        exact ho
      · rw [hm]
        exact_mod_cast hr
    obtain ⟨g, hg, hgi⟩ := h d M hd r hr f p hnw hper (max o 1) m (le_max_right _ _) ho' s t K hK k
    refine ⟨g, hg, fun i => ⟨(hgi i).1, ?_⟩⟩
    intro l hl z hz
    exact lt_trans ((hgi i).2 l (le_trans hl (le_max_left _ _)) z hz) hk
