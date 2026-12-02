import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1

-- Step opg-smooth-4-dimensional-schoenflies-problem.R1.H2.R1.H1: hypothesis H1 of reduction opg-smooth-4-dimensional-schoenflies-problem.R1.H2.R1
-- Credit: @ryanchard

open Set Metric

namespace OMA.Schoen_R1_H2_R1_H1

lemma dist_sq (x y : EuclideanSpace ℝ (Fin 4)) :
    dist x y ^ 2 = ∑ i : Fin 4, (x.ofLp i - y.ofLp i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

lemma norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = ∑ i : Fin 4, (x.ofLp i) ^ 2 := by
  have h := dist_sq x 0
  simpa using h

lemma mem_sphere_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ ∑ i : Fin 4, (x.ofLp i) ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [h0]

lemma key (N : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
    (g : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfg : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, (f x).ofLp i = g x.val.ofLp i)
    (h : ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      ∑ i : Fin 4, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, (g x i - g y i) ^ 2) :
    ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      dist x.val y.val ≤ (N : ℝ) * dist (f x) (f y) := by
  intro x y
  have hx := (mem_sphere_iff x.val).1 x.prop
  have hy := (mem_sphere_iff y.val).1 y.prop
  have h1 := h _ _ hx hy
  have e1 := dist_sq x.val y.val
  have e2 := dist_sq (f x) (f y)
  simp only [hfg] at e2
  have hsq : dist x.val y.val ^ 2 ≤ ((N : ℝ) * dist (f x) (f y)) ^ 2 := by
    rw [mul_pow, e1, e2]
    exact h1
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Nat.cast_nonneg N) dist_nonneg)).1 hsq

end OMA.Schoen_R1_H2_R1_H1

open OMA.Schoen_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1.H1 := by
  intro h2
  dsimp only at h2 ⊢
  intro P hP
  obtain ⟨N, hN⟩ := hP
  have hP' : ∃ N : ℕ, 1 ≤ N ∧ ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 →
      ∑ i : Fin 4, y i ^ 2 = 1 → ∑ i : Fin 4, (x i - y i) ^ 2 ≤
        ((N : ℕ) : ℝ) ^ 2 * ∑ i : Fin 4,
          (MvPolynomial.aeval x (P i) - MvPolynomial.aeval y (P i)) ^ 2 := by
    refine ⟨N + 1, by omega, ?_⟩
    intro x y hx hy
    let x' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨WithLp.toLp 2 x, (mem_sphere_iff _).2 (by simpa using hx)⟩
    let y' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨WithLp.toLp 2 y, (mem_sphere_iff _).2 (by simpa using hy)⟩
    have h1 := hN x' y'
    have hd : 0 ≤ dist (WithLp.toLp 2 (fun i => MvPolynomial.aeval x'.val.ofLp (P i)))
        (WithLp.toLp 2 (fun i => MvPolynomial.aeval y'.val.ofLp (P i))) := dist_nonneg
    have h2' : dist x'.val y'.val ≤ ((N + 1 : ℕ) : ℝ) *
        dist (WithLp.toLp 2 (fun i => MvPolynomial.aeval x'.val.ofLp (P i)))
          (WithLp.toLp 2 (fun i => MvPolynomial.aeval y'.val.ofLp (P i))) := by
      push_cast
      nlinarith
    have hsq := pow_le_pow_left₀ dist_nonneg h2' 2
    rw [mul_pow, dist_sq, dist_sq] at hsq
    simpa [x', y'] using hsq
  obtain ⟨m, C, hlast, hsph, hsurj, hseg⟩ := h2 P hP'
  refine ⟨C 0, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [mem_sphere_iff]
      have hx := (mem_sphere_iff x.val).1 x.prop
      simpa using hsph _ hx
    · intro hz
      obtain ⟨x, hx, hxy⟩ := hsurj z.ofLp ((mem_sphere_iff z).1 hz)
      refine ⟨⟨WithLp.toLp 2 x, (mem_sphere_iff _).2 (by simpa using hx)⟩, ?_⟩
      ext i
      simpa using hxy i
  · have step : ∀ k : ℕ, ∀ hk : k ≤ m, Relation.ReflTransGen
        (fun A B => ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            dist x.val y.val ≤ (N : ℝ) * dist
              (WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (A i)) +
                t • (WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (B i)) -
                  WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (A i))))
              (WithLp.toLp 2 (fun i => MvPolynomial.aeval y.val.ofLp (A i)) +
                t • (WithLp.toLp 2 (fun i => MvPolynomial.aeval y.val.ofLp (B i)) -
                  WithLp.toLp 2 (fun i => MvPolynomial.aeval y.val.ofLp (A i)))))
        (C 0) (C ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        obtain ⟨M, hM⟩ := hseg ⟨k, by omega⟩
        refine ⟨M, fun t ht => ?_⟩
        apply key M _ _ ?_ (hM t ht)
        intro x i
        simp only [Fin.castSucc_mk, Fin.succ_mk, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        ring
    have := step m le_rfl
    rw [← hlast]
    exact this
