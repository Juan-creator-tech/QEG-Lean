module

public import QEG.Unification.Chain.Invariants

/-!
# Weyl's theorem in rank four, by its generators

**Starting point**: the definitions of `Invariants`. A linear function `L` of the tensors of rank four has the components `t_{abcd} = L(e_a ⊗ e_b ⊗ e_c ⊗ e_d)`. If it is invariant under the proper orthochronous
isometries of `η` it is invariant under two half turns, two quarter turns and one boost, and these determine the components: the half turns kill every component whose indices do not come in pairs or are not all
different; the quarter turns identify the spatial components of one pattern; the boost in the plane `(0,1)` relates the time components to them and gives `t_{aaaa}` as the sum of the three patterns.
So `L` is a combination of the three contractions with `η` and the one with `ε` (`weyl_rank_four`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperII QEG.Unification.Grading

/-- the components of a linear function -/
noncomputable def tcomp (L : Ten 4 →ₗ[ℝ] ℝ) (a b c d : Fin 4) : ℝ := L (Pi.single ![a, b, c, d] 1)

/-- the index quadruples -/
def quad4 : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun I := (I 0, I 1, I 2, I 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv I := (vec4 I).symm
  right_inv _ := rfl

theorem sum_vec4 (f : (Fin 4 → Fin 4) → ℝ) : ∑ I, f I = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [← quad4.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem tcomp_expand (L : Ten 4 →ₗ[ℝ] ℝ) (T : Ten 4) : L T = ∑ a, ∑ b, ∑ c, ∑ d, T ![a, b, c, d] * tcomp L a b c d := by
  have h : T = ∑ I, T I • (Pi.single I 1 : Ten 4) := by
    funext J; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  rw [sum_vec4]
  simp only [map_smul, smul_eq_mul]; rfl

/-- the invariance in components -/
theorem tcomp_inv {L : Ten 4 →ₗ[ℝ] ℝ} {Λ : M4} (h : ∀ T, L (pb Λ T) = L T) (a b c d : Fin 4) :
    tcomp L a b c d = ∑ a', ∑ b', ∑ c', ∑ d', Λ a a' * Λ b b' * Λ c c' * Λ d d' * tcomp L a' b' c' d' := by
  have h1 := h (Pi.single ![a, b, c, d] 1)
  rw [tcomp_expand L (pb Λ _)] at h1
  rw [tcomp, ← h1]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => ?_
  congr 1
  show ∑ J : Fin 4 → Fin 4, (∏ i, Λ (J i) (![a', b', c', d'] i)) * (Pi.single ![a, b, c, d] 1 : Ten 4) J = _
  rw [Finset.sum_eq_single ![a, b, c, d] (fun J _ hJ => by rw [Pi.single_eq_of_ne hJ, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one, Fin.prod_univ_four]
  rfl

/-- the half turn in the plane `(1,2)` -/
def half12 : M4 := diagonal ![1, -1, -1, 1]

/-- the sign of the half turns -/
def sg1 : Fin 4 → ℤ := ![1, -1, -1, 1]
def sg2 : Fin 4 → ℤ := ![1, 1, -1, -1]

theorem tcomp_diag {L : Ten 4 →ₗ[ℝ] ℝ} {v : Fin 4 → ℝ} (h : ∀ T, L (pb (diagonal v) T) = L T) (a b c d : Fin 4) : tcomp L a b c d = v a * v b * v c * v d * tcomp L a b c d := by
  conv_lhs => rw [tcomp_inv h]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [diagonal_apply_ne' v hx]) (by simp), Finset.sum_eq_single b (fun x _ hx => by simp [diagonal_apply_ne' v hx]) (by simp),
    Finset.sum_eq_single c (fun x _ hx => by simp [diagonal_apply_ne' v hx]) (by simp), Finset.sum_eq_single d (fun x _ hx => by simp [diagonal_apply_ne' v hx]) (by simp)]
  simp only [diagonal_apply_eq]

/-- the components killed by the half turns -/
theorem tcomp_zero {L : Ten 4 →ₗ[ℝ] ℝ} (h1 : ∀ T, L (pb half12 T) = L T) (h2 : ∀ T, L (pb rot2 T) = L T) {a b c d : Fin 4}
    (h : sg1 a * sg1 b * sg1 c * sg1 d = -1 ∨ sg2 a * sg2 b * sg2 c * sg2 d = -1) : tcomp L a b c d = 0 := by
  have e1 : ∀ i, (![1, -1, -1, 1] : Fin 4 → ℝ) i = sg1 i := fun i => by fin_cases i <;> simp [sg1]
  have e2 : ∀ i, (![1, 1, -1, -1] : Fin 4 → ℝ) i = sg2 i := fun i => by fin_cases i <;> simp [sg2]
  rcases h with h | h
  · have := tcomp_diag h1 a b c d
    rw [e1, e1, e1, e1] at this
    have h' : ((sg1 a : ℝ) * sg1 b * sg1 c * sg1 d) = -1 := by exact_mod_cast h
    rw [h'] at this; linarith
  · have := tcomp_diag h2 a b c d
    rw [e2, e2, e2, e2] at this
    have h' : ((sg2 a : ℝ) * sg2 b * sg2 c * sg2 d) = -1 := by exact_mod_cast h
    rw [h'] at this; linarith

/-- a signed permutation -/
theorem tcomp_perm {L : Ten 4 →ₗ[ℝ] ℝ} {Λ : M4} (h : ∀ T, L (pb Λ T) = L T) (π : Fin 4 → Fin 4) (s : Fin 4 → ℝ) (hΛ : ∀ i j, Λ i j = if j = π i then s i else 0) (a b c d : Fin 4) :
    tcomp L a b c d = s a * s b * s c * s d * tcomp L (π a) (π b) (π c) (π d) := by
  rw [tcomp_inv h]
  rw [Finset.sum_eq_single (π a) (fun x _ hx => by simp [hΛ, hx]) (by simp), Finset.sum_eq_single (π b) (fun x _ hx => by simp [hΛ, hx]) (by simp),
    Finset.sum_eq_single (π c) (fun x _ hx => by simp [hΛ, hx]) (by simp), Finset.sum_eq_single (π d) (fun x _ hx => by simp [hΛ, hx]) (by simp)]
  simp only [hΛ, ite_true]

/-- the entries of `η` and twelve times those of `ε`, as integers -/
def etaZ (a b : Fin 4) : ℤ := if a = b then ![1, -1, -1, -1] a else 0
def topZ (a b c d : Fin 4) : ℤ := ((b : ℤ) - a) * ((c : ℤ) - a) * ((d : ℤ) - a) * ((c : ℤ) - b) * ((d : ℤ) - b) * ((d : ℤ) - c)

theorem etaZ_eq (a b : Fin 4) : eta a b = (etaZ a b : ℝ) := by fin_cases a <;> fin_cases b <;> simp [eta, etaZ]
theorem eps_int (a b c d : Fin 4) : eps a b c d = (topZ a b c d : ℝ) / 12 := by rw [eps_eq]; unfold TopE topZ; push_cast; rfl
theorem zero_int : ∀ a b c d : Fin 4, (sg1 a * sg1 b * sg1 c * sg1 d = -1 ∨ sg2 a * sg2 b * sg2 c * sg2 d = -1) →
    etaZ a b * etaZ c d = 0 ∧ etaZ a c * etaZ b d = 0 ∧ etaZ a d * etaZ b c = 0 ∧ topZ a b c d = 0 := by decide +kernel

/-- the index quadruples that the half turns leave, pairs and four different indices, with the values of the three products of `η` and of `ε` -/
def nzL : List ((Fin 4 × Fin 4 × Fin 4 × Fin 4) × ℤ × ℤ × ℤ × ℤ) :=
  [((0, 0, 0, 0), 1, 1, 1, 0), ((0, 0, 1, 1), -1, 0, 0, 0), ((0, 0, 2, 2), -1, 0, 0, 0), ((0, 0, 3, 3), -1, 0, 0, 0),
   ((0, 1, 0, 1), 0, -1, 0, 0), ((0, 1, 1, 0), 0, 0, -1, 0), ((0, 1, 2, 3), 0, 0, 0, 1), ((0, 1, 3, 2), 0, 0, 0, -1),
   ((0, 2, 0, 2), 0, -1, 0, 0), ((0, 2, 1, 3), 0, 0, 0, -1), ((0, 2, 2, 0), 0, 0, -1, 0), ((0, 2, 3, 1), 0, 0, 0, 1),
   ((0, 3, 0, 3), 0, -1, 0, 0), ((0, 3, 1, 2), 0, 0, 0, 1), ((0, 3, 2, 1), 0, 0, 0, -1), ((0, 3, 3, 0), 0, 0, -1, 0),
   ((1, 0, 0, 1), 0, 0, -1, 0), ((1, 0, 1, 0), 0, -1, 0, 0), ((1, 0, 2, 3), 0, 0, 0, -1), ((1, 0, 3, 2), 0, 0, 0, 1),
   ((1, 1, 0, 0), -1, 0, 0, 0), ((1, 1, 1, 1), 1, 1, 1, 0), ((1, 1, 2, 2), 1, 0, 0, 0), ((1, 1, 3, 3), 1, 0, 0, 0),
   ((1, 2, 0, 3), 0, 0, 0, 1), ((1, 2, 1, 2), 0, 1, 0, 0), ((1, 2, 2, 1), 0, 0, 1, 0), ((1, 2, 3, 0), 0, 0, 0, -1),
   ((1, 3, 0, 2), 0, 0, 0, -1), ((1, 3, 1, 3), 0, 1, 0, 0), ((1, 3, 2, 0), 0, 0, 0, 1), ((1, 3, 3, 1), 0, 0, 1, 0),
   ((2, 0, 0, 2), 0, 0, -1, 0), ((2, 0, 1, 3), 0, 0, 0, 1), ((2, 0, 2, 0), 0, -1, 0, 0), ((2, 0, 3, 1), 0, 0, 0, -1),
   ((2, 1, 0, 3), 0, 0, 0, -1), ((2, 1, 1, 2), 0, 0, 1, 0), ((2, 1, 2, 1), 0, 1, 0, 0), ((2, 1, 3, 0), 0, 0, 0, 1),
   ((2, 2, 0, 0), -1, 0, 0, 0), ((2, 2, 1, 1), 1, 0, 0, 0), ((2, 2, 2, 2), 1, 1, 1, 0), ((2, 2, 3, 3), 1, 0, 0, 0),
   ((2, 3, 0, 1), 0, 0, 0, 1), ((2, 3, 1, 0), 0, 0, 0, -1), ((2, 3, 2, 3), 0, 1, 0, 0), ((2, 3, 3, 2), 0, 0, 1, 0),
   ((3, 0, 0, 3), 0, 0, -1, 0), ((3, 0, 1, 2), 0, 0, 0, -1), ((3, 0, 2, 1), 0, 0, 0, 1), ((3, 0, 3, 0), 0, -1, 0, 0),
   ((3, 1, 0, 2), 0, 0, 0, 1), ((3, 1, 1, 3), 0, 0, 1, 0), ((3, 1, 2, 0), 0, 0, 0, -1), ((3, 1, 3, 1), 0, 1, 0, 0),
   ((3, 2, 0, 1), 0, 0, 0, -1), ((3, 2, 1, 0), 0, 0, 0, 1), ((3, 2, 2, 3), 0, 0, 1, 0), ((3, 2, 3, 2), 0, 1, 0, 0),
   ((3, 3, 0, 0), -1, 0, 0, 0), ((3, 3, 1, 1), 1, 0, 0, 0), ((3, 3, 2, 2), 1, 0, 0, 0), ((3, 3, 3, 3), 1, 1, 1, 0)]

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nz_mem : ∀ a b c d : Fin 4, ¬(sg1 a * sg1 b * sg1 c * sg1 d = -1 ∨ sg2 a * sg2 b * sg2 c * sg2 d = -1) →
    ((a, b, c, d), etaZ a b * etaZ c d, etaZ a c * etaZ b d, etaZ a d * etaZ b c, topZ a b c d / 12) ∈ nzL ∧ 12 * (topZ a b c d / 12) = topZ a b c d := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- **Weyl's first fundamental theorem in rank four**: a linear function of the rank-four tensors that is invariant under the proper orthochronous isometries of `η` is a combination of the complete contractions with
`η` and `ε`. -/
theorem weyl_rank_four (L : Ten 4 →ₗ[ℝ] ℝ) (hL : ∀ Λ : M4, Λᵀ * eta * Λ = eta → Λ.det = 1 → 0 < Λ 0 0 → ∀ T, L (pb Λ T) = L T) :
    ∃ x₁ x₂ x₃ x₄ : ℝ, ∀ T, L T = x₁ * contr₁ (cur4 T) + x₂ * contr₂ (cur4 T) + x₃ * contr₃ (cur4 T) + x₄ * contr₄ (cur4 T) := by
  have i1 : ∀ T, L (pb half12 T) = L T := hL _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [half12, eta, Matrix.mul_apply, Matrix.diagonal_apply])
    (by simp [half12, det_diagonal, Fin.prod_univ_four]) (by simp [half12])
  have i2 : ∀ T, L (pb rot2 T) = L T := hL _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, eta, Matrix.mul_apply, Matrix.diagonal_apply])
    (by simp [rot2, det_diagonal, Fin.prod_univ_four]) (by simp [rot2])
  have i3 : ∀ T, L (pb lz T) = L T := hL _ gens_lorentz.1 (by simp [lz, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]) (by simp [lz])
  have i4 : ∀ T, L (pb lx T) = L T := hL _ gens_lorentz.2.1 (by simp [lx, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]) (by simp [lx])
  have i5 : ∀ T, L (pb lb T) = L T := hL _ gens_lorentz.2.2 (by simp [lb, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; norm_num) (by simp [lb])
  have z : ∀ a b c d : Fin 4, (sg1 a * sg1 b * sg1 c * sg1 d = -1 ∨ sg2 a * sg2 b * sg2 c * sg2 d = -1) → tcomp L a b c d = 0 := fun _ _ _ _ h => tcomp_zero i1 i2 h
  have pz := tcomp_perm i3 ![0, 2, 1, 3] ![1, -1, 1, 1] (fun i j => by fin_cases i <;> fin_cases j <;> simp [lz])
  have px := tcomp_perm i4 ![0, 1, 3, 2] ![1, 1, -1, 1] (fun i j => by fin_cases i <;> fin_cases j <;> simp [lx])
  have bo := tcomp_inv i5
  obtain ⟨α, hα⟩ : ∃ α, α = tcomp L 1 1 2 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = tcomp L 1 2 1 2 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = tcomp L 1 2 2 1 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = tcomp L 0 1 2 3 := ⟨_, rfl⟩
  have t1122 : tcomp L 1 1 2 2 = α := hα.symm
  have t1212 : tcomp L 1 2 1 2 = β := hβ.symm
  have t1221 : tcomp L 1 2 2 1 = γ := hγ.symm
  have t0123 : tcomp L 0 1 2 3 = ε := hε.symm
  have t0132 : tcomp L 0 1 3 2 = -ε := by
    have h : tcomp L 0 1 3 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 0 1 2 3 := px 0 1 3 2
    rw [h, t0123]; ring
  have t0213 : tcomp L 0 2 1 3 = -ε := by
    have h : tcomp L 0 2 1 3 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 0 1 2 3 := pz 0 2 1 3
    rw [h, t0123]; ring
  have t0231 : tcomp L 0 2 3 1 = ε := by
    have h : tcomp L 0 2 3 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 0 1 3 2 := pz 0 2 3 1
    rw [h, t0132]; ring
  have t0312 : tcomp L 0 3 1 2 = ε := by
    have h : tcomp L 0 3 1 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 0 2 1 3 := px 0 3 1 2
    rw [h, t0213]; ring
  have t0321 : tcomp L 0 3 2 1 = -ε := by
    have h : tcomp L 0 3 2 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 0 3 1 2 := pz 0 3 2 1
    rw [h, t0312]; ring
  have t1133 : tcomp L 1 1 3 3 = α := by
    have h : tcomp L 1 1 3 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 1 2 2 := px 1 1 3 3
    rw [h, t1122]; ring
  have t1313 : tcomp L 1 3 1 3 = β := by
    have h : tcomp L 1 3 1 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 2 1 2 := px 1 3 1 3
    rw [h, t1212]; ring
  have t1331 : tcomp L 1 3 3 1 = γ := by
    have h : tcomp L 1 3 3 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 2 2 1 := px 1 3 3 1
    rw [h, t1221]; ring
  have t2112 : tcomp L 2 1 1 2 = γ := by
    have h : tcomp L 2 1 1 2 = (1 : ℝ) * (-1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 1 2 2 1 := pz 2 1 1 2
    rw [h, t1221]; ring
  have t2121 : tcomp L 2 1 2 1 = β := by
    have h : tcomp L 2 1 2 1 = (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 1 2 1 2 := pz 2 1 2 1
    rw [h, t1212]; ring
  have t2211 : tcomp L 2 2 1 1 = α := by
    have h : tcomp L 2 2 1 1 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (-1 : ℝ) * tcomp L 1 1 2 2 := pz 2 2 1 1
    rw [h, t1122]; ring
  have t2233 : tcomp L 2 2 3 3 = α := by
    have h : tcomp L 2 2 3 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 1 3 3 := pz 2 2 3 3
    rw [h, t1133]; ring
  have t2323 : tcomp L 2 3 2 3 = β := by
    have h : tcomp L 2 3 2 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 3 1 3 := pz 2 3 2 3
    rw [h, t1313]; ring
  have t2332 : tcomp L 2 3 3 2 = γ := by
    have h : tcomp L 2 3 3 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 3 3 1 := pz 2 3 3 2
    rw [h, t1331]; ring
  have t3113 : tcomp L 3 1 1 3 = γ := by
    have h : tcomp L 3 1 1 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 1 1 2 := px 3 1 1 3
    rw [h, t2112]; ring
  have t3131 : tcomp L 3 1 3 1 = β := by
    have h : tcomp L 3 1 3 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 1 2 1 := px 3 1 3 1
    rw [h, t2121]; ring
  have t3223 : tcomp L 3 2 2 3 = γ := by
    have h : tcomp L 3 2 2 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 3 1 1 3 := pz 3 2 2 3
    rw [h, t3113]; ring
  have t3232 : tcomp L 3 2 3 2 = β := by
    have h : tcomp L 3 2 3 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 3 1 3 1 := pz 3 2 3 2
    rw [h, t3131]; ring
  have t3311 : tcomp L 3 3 1 1 = α := by
    have h : tcomp L 3 3 1 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 2 1 1 := px 3 3 1 1
    rw [h, t2211]; ring
  have t3322 : tcomp L 3 3 2 2 = α := by
    have h : tcomp L 3 3 2 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 3 3 1 1 := pz 3 3 2 2
    rw [h, t3311]; ring
  have b0022 := bo 0 0 2 2
  simp [lb, Fin.sum_univ_four] at b0022
  have t0022 : tcomp L 0 0 2 2 = -α := by linarith [b0022, z 0 1 2 2 (by decide), z 1 0 2 2 (by decide), t1122]
  have b2200 := bo 2 2 0 0
  simp [lb, Fin.sum_univ_four] at b2200
  have t2200 : tcomp L 2 2 0 0 = -α := by linarith [b2200, z 2 2 0 1 (by decide), z 2 2 1 0 (by decide), t2211]
  have b0202 := bo 0 2 0 2
  simp [lb, Fin.sum_univ_four] at b0202
  have t0202 : tcomp L 0 2 0 2 = -β := by linarith [b0202, z 0 2 1 2 (by decide), z 1 2 0 2 (by decide), t1212]
  have b2020 := bo 2 0 2 0
  simp [lb, Fin.sum_univ_four] at b2020
  have t2020 : tcomp L 2 0 2 0 = -β := by linarith [b2020, z 2 0 2 1 (by decide), z 2 1 2 0 (by decide), t2121]
  have b0220 := bo 0 2 2 0
  simp [lb, Fin.sum_univ_four] at b0220
  have t0220 : tcomp L 0 2 2 0 = -γ := by linarith [b0220, z 0 2 2 1 (by decide), z 1 2 2 0 (by decide), t1221]
  have b2002 := bo 2 0 0 2
  simp [lb, Fin.sum_univ_four] at b2002
  have t2002 : tcomp L 2 0 0 2 = -γ := by linarith [b2002, z 2 0 1 2 (by decide), z 2 1 0 2 (by decide), t2112]
  have t0011 : tcomp L 0 0 1 1 = -α := by
    have h : tcomp L 0 0 1 1 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (-1 : ℝ) * tcomp L 0 0 2 2 := pz 0 0 1 1
    rw [h, t0022]; ring
  have t0033 : tcomp L 0 0 3 3 = -α := by
    have h : tcomp L 0 0 3 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 0 0 2 2 := px 0 0 3 3
    rw [h, t0022]; ring
  have t0101 : tcomp L 0 1 0 1 = -β := by
    have h : tcomp L 0 1 0 1 = (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 0 2 0 2 := pz 0 1 0 1
    rw [h, t0202]; ring
  have t0110 : tcomp L 0 1 1 0 = -γ := by
    have h : tcomp L 0 1 1 0 = (1 : ℝ) * (-1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 0 2 2 0 := pz 0 1 1 0
    rw [h, t0220]; ring
  have t0303 : tcomp L 0 3 0 3 = -β := by
    have h : tcomp L 0 3 0 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 0 2 0 2 := px 0 3 0 3
    rw [h, t0202]; ring
  have t0330 : tcomp L 0 3 3 0 = -γ := by
    have h : tcomp L 0 3 3 0 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 0 2 2 0 := px 0 3 3 0
    rw [h, t0220]; ring
  have t1001 : tcomp L 1 0 0 1 = -γ := by
    have h : tcomp L 1 0 0 1 = (-1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 2 0 0 2 := pz 1 0 0 1
    rw [h, t2002]; ring
  have t1010 : tcomp L 1 0 1 0 = -β := by
    have h : tcomp L 1 0 1 0 = (-1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 2 0 2 0 := pz 1 0 1 0
    rw [h, t2020]; ring
  have t1100 : tcomp L 1 1 0 0 = -α := by
    have h : tcomp L 1 1 0 0 = (-1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 2 0 0 := pz 1 1 0 0
    rw [h, t2200]; ring
  have t3003 : tcomp L 3 0 0 3 = -γ := by
    have h : tcomp L 3 0 0 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 0 0 2 := px 3 0 0 3
    rw [h, t2002]; ring
  have t3030 : tcomp L 3 0 3 0 = -β := by
    have h : tcomp L 3 0 3 0 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 0 2 0 := px 3 0 3 0
    rw [h, t2020]; ring
  have t3300 : tcomp L 3 3 0 0 = -α := by
    have h : tcomp L 3 3 0 0 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 2 0 0 := px 3 3 0 0
    rw [h, t2200]; ring
  have b1023 := bo 1 0 2 3
  simp [lb, Fin.sum_univ_four] at b1023
  have t1023 : tcomp L 1 0 2 3 = -ε := by linarith [b1023, z 0 0 2 3 (by decide), z 1 1 2 3 (by decide), t0123]
  have t1032 : tcomp L 1 0 3 2 = ε := by
    have h : tcomp L 1 0 3 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 1 0 2 3 := px 1 0 3 2
    rw [h, t1023]; ring
  have t2013 : tcomp L 2 0 1 3 = ε := by
    have h : tcomp L 2 0 1 3 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 1 0 2 3 := pz 2 0 1 3
    rw [h, t1023]; ring
  have t2031 : tcomp L 2 0 3 1 = -ε := by
    have h : tcomp L 2 0 3 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 1 0 3 2 := pz 2 0 3 1
    rw [h, t1032]; ring
  have t3012 : tcomp L 3 0 1 2 = -ε := by
    have h : tcomp L 3 0 1 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 2 0 1 3 := px 3 0 1 2
    rw [h, t2013]; ring
  have t3021 : tcomp L 3 0 2 1 = ε := by
    have h : tcomp L 3 0 2 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 3 0 1 2 := pz 3 0 2 1
    rw [h, t3012]; ring
  have b1203 := bo 1 2 0 3
  simp [lb, Fin.sum_univ_four] at b1203
  have t1203 : tcomp L 1 2 0 3 = ε := by linarith [b1203, z 0 2 0 3 (by decide), z 1 2 1 3 (by decide), t0213]
  have t1302 : tcomp L 1 3 0 2 = -ε := by
    have h : tcomp L 1 3 0 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 1 2 0 3 := px 1 3 0 2
    rw [h, t1203]; ring
  have t2103 : tcomp L 2 1 0 3 = -ε := by
    have h : tcomp L 2 1 0 3 = (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 2 0 3 := pz 2 1 0 3
    rw [h, t1203]; ring
  have t2301 : tcomp L 2 3 0 1 = ε := by
    have h : tcomp L 2 3 0 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 1 3 0 2 := pz 2 3 0 1
    rw [h, t1302]; ring
  have t3102 : tcomp L 3 1 0 2 = ε := by
    have h : tcomp L 3 1 0 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 2 1 0 3 := px 3 1 0 2
    rw [h, t2103]; ring
  have t3201 : tcomp L 3 2 0 1 = -ε := by
    have h : tcomp L 3 2 0 1 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * tcomp L 3 1 0 2 := pz 3 2 0 1
    rw [h, t3102]; ring
  have b1230 := bo 1 2 3 0
  simp [lb, Fin.sum_univ_four] at b1230
  have t1230 : tcomp L 1 2 3 0 = -ε := by linarith [b1230, z 0 2 3 0 (by decide), z 1 2 3 1 (by decide), t0231]
  have t1320 : tcomp L 1 3 2 0 = ε := by
    have h : tcomp L 1 3 2 0 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 1 2 3 0 := px 1 3 2 0
    rw [h, t1230]; ring
  have t2130 : tcomp L 2 1 3 0 = ε := by
    have h : tcomp L 2 1 3 0 = (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 2 3 0 := pz 2 1 3 0
    rw [h, t1230]; ring
  have t2310 : tcomp L 2 3 1 0 = -ε := by
    have h : tcomp L 2 3 1 0 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 1 3 2 0 := pz 2 3 1 0
    rw [h, t1320]; ring
  have t3120 : tcomp L 3 1 2 0 = -ε := by
    have h : tcomp L 3 1 2 0 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 2 1 3 0 := px 3 1 2 0
    rw [h, t2130]; ring
  have t3210 : tcomp L 3 2 1 0 = ε := by
    have h : tcomp L 3 2 1 0 = (1 : ℝ) * (1 : ℝ) * (-1 : ℝ) * (1 : ℝ) * tcomp L 3 1 2 0 := pz 3 2 1 0
    rw [h, t3120]; ring
  have b0000 := bo 0 0 0 0
  simp [lb, Fin.sum_univ_four] at b0000
  have b0011 := bo 0 0 1 1
  simp [lb, Fin.sum_univ_four] at b0011
  have t0000 : tcomp L 0 0 0 0 = α + β + γ := by linarith [b0000, b0011, z 0 0 0 1 (by decide), z 0 0 1 0 (by decide), z 0 1 0 0 (by decide), z 0 1 1 1 (by decide), z 1 0 0 0 (by decide), z 1 0 1 1 (by decide), z 1 1 0 1 (by decide), z 1 1 1 0 (by decide), t0011, t0101, t0110, t1001, t1010, t1100]
  have t1111 : tcomp L 1 1 1 1 = α + β + γ := by linarith [b0000, b0011, z 0 0 0 1 (by decide), z 0 0 1 0 (by decide), z 0 1 0 0 (by decide), z 0 1 1 1 (by decide), z 1 0 0 0 (by decide), z 1 0 1 1 (by decide), z 1 1 0 1 (by decide), z 1 1 1 0 (by decide), t0011, t0101, t0110, t1001, t1010, t1100]
  have t2222 : tcomp L 2 2 2 2 = α + β + γ := by
    have h : tcomp L 2 2 2 2 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 1 1 1 1 := pz 2 2 2 2
    rw [h, t1111]; ring
  have t3333 : tcomp L 3 3 3 3 = α + β + γ := by
    have h : tcomp L 3 3 3 3 = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * tcomp L 2 2 2 2 := px 3 3 3 3
    rw [h, t2222]; ring
  refine ⟨α, β, γ, ε, fun T => ?_⟩
  rw [tcomp_expand L T]
  have hall : ∀ q ∈ nzL, tcomp L q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 = α * (q.2.1 : ℝ) + β * (q.2.2.1 : ℝ) + γ * (q.2.2.2.1 : ℝ) + ε * (q.2.2.2.2 : ℝ) := by
    unfold nzL
    refine List.forall_mem_cons.2 ⟨t0000.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0011.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0022.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0033.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0101.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0110.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0123.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0132.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0202.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0213.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0220.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0231.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0303.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0312.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0321.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t0330.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1001.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1010.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1023.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1032.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1100.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1111.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1122.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1133.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1203.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1212.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1221.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1230.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1302.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1313.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1320.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t1331.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2002.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2013.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2020.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2031.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2103.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2112.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2121.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2130.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2200.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2211.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2222.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2233.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2301.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2310.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2323.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t2332.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3003.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3012.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3021.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3030.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3102.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3113.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3120.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3131.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3201.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3210.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3223.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3232.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3300.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3311.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3322.trans (by simp), ?_⟩
    refine List.forall_mem_cons.2 ⟨t3333.trans (by simp), ?_⟩
    exact fun q hq => absurd hq List.not_mem_nil
  have hz : ∀ a b c d : Fin 4, tcomp L a b c d = α * (eta a b * eta c d) + β * (eta a c * eta b d) + γ * (eta a d * eta b c) + ε * eps a b c d := by
    intro a b c d
    by_cases h : sg1 a * sg1 b * sg1 c * sg1 d = -1 ∨ sg2 a * sg2 b * sg2 c * sg2 d = -1
    · obtain ⟨h1, h2, h3, h4⟩ := zero_int a b c d h
      rw [z _ _ _ _ h, eps_int, etaZ_eq, etaZ_eq, etaZ_eq, etaZ_eq, etaZ_eq, etaZ_eq, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, h1, h2, h3, h4]; simp
    · rw [eps_int, etaZ_eq, etaZ_eq, etaZ_eq, etaZ_eq, etaZ_eq, etaZ_eq, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul]
      obtain ⟨h1, h2⟩ := nz_mem a b c d h
      rw [← h2]
      refine (hall _ h1).trans ?_
      push_cast; ring
  have c1 : ∀ R : T4, contr₁ R = ∑ a, ∑ b, ∑ c, ∑ d, eta a b * eta c d * R a b c d := fun R => by simp [contr₁, eta, Matrix.diagonal_apply]
  have c2 : ∀ R : T4, contr₂ R = ∑ a, ∑ b, ∑ c, ∑ d, eta a c * eta b d * R a b c d := fun R => by simp [contr₂, eta, Matrix.diagonal_apply]
  have c3 : ∀ R : T4, contr₃ R = ∑ a, ∑ b, ∑ c, ∑ d, eta a d * eta b c * R a b c d := fun R => by simp [contr₃, eta, Matrix.diagonal_apply]
  rw [c1, c2, c3, contr₄]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hz]; unfold cur4; ring


end QEG.Unification.Chain
