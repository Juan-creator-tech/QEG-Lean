module

public import Mathlib

/-!
# Paper V: cross-sector syzygies, the causal action cell and the localized shell

Mathematical cores of the metrological section of Paper V.

* Cross-sector syzygies: `maxwell_syzygy` (the four Maxwell coordinates through the two
  master responses), `static_force_laws` (modal form of the Newton and Coulomb laws),
  `vacuum_cell_syzygies` (gap, vacuum density, quartic coupling and `Λ E_*² = 4G/c⁷`),
  `primitive_residues` (the residue triple, `16π K_Z α_prim = 1`).
* Causal action cell: `torsional_chain`; the carrier return subgroup
  `return_subgroup`, `return_subgroup_descent`, `returnCircle` (`ℝ ⧸ R ≃ AddCircle A_*`).
* Localized shell: `hessian_five_design` (rank-two Hessian exactness on an antipodal
  equal-weight shell fixes every moment through degree five), `doubled_iff`
  (shell `{± u_a}` of `N = 2m` points), `tight_bound` (`m ≥ 6`, hence `N ≥ 12`),
  `ico_exact` (the icosahedral six lines attain it, so `N_min = 12`),
  `tight_equiangular` (every equality case has `|u_a · u_b|² = 1/5`),
  `hessian_of_fourth` (the converse moment criterion).
* Decagonal transverse shell: `decagon_angles` (the two antipodal `C₅` orbits project to
  the ten angles `θ + mπ/5`), `decagon_circumradius` (`R₁₀ = r₀ φ`), `caliper_ratio`
  (`r_c / r₀ = 1 + √5`).
* Scale-Haar depth: `scale_haar_unique` (gluing, scale invariance and the normalization of
  the dilation generator force `D(a,b) = log(b/a)`), `packing_depth`
  (`∫_{r₀}^{r_c} dr/r = log(1+√5)`); `localized_phase_invariance`.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperV

def shellQuad (v : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, v i * S i j * v j
def tr3 (S : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, S i i
def trm3 (S T : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, S i j * T j i
def kd (i j : Fin 3) : ℝ := if i = j then 1 else 0
def Sym3 (S : Fin 3 → Fin 3 → ℝ) : Prop := ∀ i j, S i j = S j i
def Eij (i j : Fin 3) : Fin 3 → Fin 3 → ℝ := fun p q => kd p i * kd q j + kd p j * kd q i

def HessianExact {ι : Type*} [Fintype ι] (n : ι → Fin 3 → ℝ) : Prop :=
  ∀ S T, Sym3 S → Sym3 T →
    (1 / (Fintype.card ι : ℝ)) * ∑ a, shellQuad (n a) S * shellQuad (n a) T = (tr3 S * tr3 T + 2 * trm3 S T) / 15

lemma kd_sum (a d : Fin 3) : ∑ p, kd p a * kd p d = kd a d := by simp [kd, eq_comm]
lemma kd_comm (a b : Fin 3) : kd a b = kd b a := by simp [kd, eq_comm]
lemma kd_key (a b c d : Fin 3) :
    ∑ p, ∑ q, (kd p a * kd q b) * (kd q c * kd p d) = kd a d * kd b c := by
  calc ∑ p, ∑ q, (kd p a * kd q b) * (kd q c * kd p d)
      = ∑ p, (kd p a * kd p d) * ∑ q, (kd q b * kd q c) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    _ = kd a d * kd b c := by rw [← Finset.sum_mul, kd_sum, kd_sum]
lemma trm3_Eij (i j k l : Fin 3) : trm3 (Eij i j) (Eij k l) = 2 * (kd i l * kd j k + kd i k * kd j l) := by
  simp only [trm3, Eij, add_mul, mul_add, Finset.sum_add_distrib, kd_key]
  rw [kd_comm j l, kd_comm j k]; ring
lemma shellQuad_Eij (v : Fin 3 → ℝ) (i j : Fin 3) : shellQuad v (Eij i j) = 2 * (v i * v j) := by
  simp [shellQuad, Eij, kd, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul]; ring
lemma tr3_Eij (i j : Fin 3) : tr3 (Eij i j) = 2 * kd i j := by
  simp only [tr3, Eij, Finset.sum_add_distrib]
  rw [kd_sum i j, kd_sum j i, kd_comm j i]; ring
lemma Eij_symm (i j : Fin 3) : Sym3 (Eij i j) := fun p q => by simp only [Eij]; ring

variable {ι : Type*} [Fintype ι]

/-- Polarization of rank-two Hessian exactness gives the isotropic fourth moment tensor. -/
theorem fourth_moment (n : ι → Fin 3 → ℝ) (hX : HessianExact n) (i j k l : Fin 3) :
    (1 / (Fintype.card ι : ℝ)) * ∑ a, n a i * n a j * n a k * n a l
      = (kd i j * kd k l + kd i k * kd j l + kd i l * kd j k) / 15 := by
  have h := hX (Eij i j) (Eij k l) (Eij_symm i j) (Eij_symm k l)
  simp only [shellQuad_Eij, tr3_Eij, trm3_Eij] at h
  have hs : ∑ a, 2 * (n a i * n a j) * (2 * (n a k * n a l))
      = 4 * ∑ a, n a i * n a j * n a k * n a l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hs] at h
  have : (1 / (Fintype.card ι : ℝ)) * (4 * ∑ a, n a i * n a j * n a k * n a l)
      = 4 * ((1 / (Fintype.card ι : ℝ)) * ∑ a, n a i * n a j * n a k * n a l) := by ring
  rw [this] at h; linarith

/-- Contraction of the fourth moment gives the exact second moment `δ/3`. -/
theorem second_moment (n : ι → Fin 3 → ℝ) (hX : HessianExact n)
    (hunit : ∀ a, ∑ k, n a k ^ 2 = 1) (i j : Fin 3) :
    (1 / (Fintype.card ι : ℝ)) * ∑ a, n a i * n a j = kd i j / 3 := by
  have hsplit : ∑ a, n a i * n a j = ∑ k, ∑ a, n a i * n a j * n a k * n a k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ k, n a i * n a j * n a k * n a k = n a i * n a j * ∑ k, n a k ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hunit]; ring
  rw [hsplit, Finset.mul_sum]
  simp only [fourth_moment n hX]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ k, kd k k = 3 := by simp [kd]
  have hik : ∑ k, kd i k * kd j k = kd i j := by
    rw [← kd_sum i j]; exact Finset.sum_congr rfl fun k _ => by rw [kd_comm i k, kd_comm j k]
  rw [h3, hik]; ring

/-- Antipodality kills every odd moment. -/
theorem odd_vanish (n : ι → Fin 3 → ℝ) (σ : ι ≃ ι) (hσ : ∀ a, n (σ a) = - n a)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ∀ v, f (-v) = - f v) : ∑ a, f (n a) = 0 := by
  have h : ∑ a, f (n (σ a)) = ∑ a, f (n a) := Equiv.sum_comp σ (fun a => f (n a))
  simp only [hσ, hf, Finset.sum_neg_distrib] at h
  linarith

/-- **Rank-two Hessian exactness is an antipodal spherical 5-design**: every moment through degree five equals the isotropic one. -/
theorem hessian_five_design (n : ι → Fin 3 → ℝ) (hX : HessianExact n)
    (hunit : ∀ a, ∑ k, n a k ^ 2 = 1) (σ : ι ≃ ι) (hσ : ∀ a, n (σ a) = - n a) :
    (∀ i, ∑ a, n a i = 0) ∧
    (∀ i j, (1 / (Fintype.card ι : ℝ)) * ∑ a, n a i * n a j = kd i j / 3) ∧
    (∀ i j k, ∑ a, n a i * n a j * n a k = 0) ∧
    (∀ i j k l, (1 / (Fintype.card ι : ℝ)) * ∑ a, n a i * n a j * n a k * n a l
      = (kd i j * kd k l + kd i k * kd j l + kd i l * kd j k) / 15) ∧
    (∀ i j k l p, ∑ a, n a i * n a j * n a k * n a l * n a p = 0) := by
  refine ⟨fun i => ?_, second_moment n hX hunit, fun i j k => ?_, fourth_moment n hX,
    fun i j k l p => ?_⟩
  · exact odd_vanish n σ hσ (fun v => v i) (fun v => by simp)
  · exact odd_vanish n σ hσ (fun v => v i * v j * v k) (fun v => by simp)
  · exact odd_vanish n σ hσ (fun v => v i * v j * v k * v l * v p) (fun v => by simp)

/-- The doubled antipodal family `{± u_a}` is Hessian-exact iff the pair family is. -/
theorem doubled_iff {m : ℕ} (u : Fin m → Fin 3 → ℝ) :
    HessianExact (Sum.elim u (fun a => - u a)) ↔
      ∀ S T, Sym3 S → Sym3 T →
        (1 / (m:ℝ)) * ∑ a, shellQuad (u a) S * shellQuad (u a) T = (tr3 S * tr3 T + 2 * trm3 S T) / 15 := by
  have hq : ∀ v S, shellQuad (-v) S = shellQuad v S := fun v S => by simp [shellQuad]
  unfold HessianExact
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hq, Fintype.card_sum,
    Fintype.card_fin]
  constructor <;> intro h S T hS hT <;> have := h S T hS hT <;> push_cast at this ⊢
  · rw [← this]; field_simp
  · rw [← this]; field_simp



def PairHessianExact {m : ℕ} (u : Fin m → Fin 3 → ℝ) : Prop :=
  ∀ S T, Sym3 S → Sym3 T →
    (1 / (m:ℝ)) * ∑ a, shellQuad (u a) S * shellQuad (u a) T = (tr3 S * tr3 T + 2 * trm3 S T) / 15

def symOf (x : Fin 6 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![x 0, x 3, x 4], ![x 3, x 1, x 5], ![x 4, x 5, x 2]]

lemma symOf_symm (x : Fin 6 → ℝ) : Sym3 (symOf x) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

noncomputable def quadMap {m : ℕ} (u : Fin m → Fin 3 → ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x a := shellQuad (u a) (symOf x)
  map_add' x y := by
    funext a; simp [shellQuad, symOf, Fin.sum_univ_three]; ring
  map_smul' c x := by
    funext a; simp [shellQuad, symOf, Fin.sum_univ_three]; ring

/-- **Tight-design bound**: an exact Hessian cubature by `m` lines needs `m ≥ 6`, hence `N ≥ 12`. -/
theorem tight_bound {m : ℕ} (u : Fin m → Fin 3 → ℝ) (hu : PairHessianExact u) : 6 ≤ m := by
  by_contra h
  rw [not_le] at h
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := quadMap u) (by simp; omega)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hk
  have hLx : ∀ a, shellQuad (u a) (symOf x) = 0 := fun a => congrFun (LinearMap.mem_ker.mp hx) a
  have hS := hu (symOf x) (symOf x) (symOf_symm x) (symOf_symm x)
  simp only [hLx, mul_zero, Finset.sum_const_zero] at hS
  simp [tr3, trm3, symOf, Fin.sum_univ_three] at hS
  apply hx0
  have h0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3),
      sq_nonneg (x 4), sq_nonneg (x 5), sq_nonneg (x 0 + x 1 + x 2)]
  funext i; fin_cases i <;> simp [h0]

lemma shellQuad_outer (v w : Fin 3 → ℝ) : shellQuad v (fun p q => w p * w q) = (∑ i, v i * w i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]; unfold shellQuad
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma shellQuad_id (v : Fin 3 → ℝ) : shellQuad v (fun p q => kd p q) = ∑ i, v i ^ 2 := by
  simp [shellQuad, kd, mul_ite, ite_mul, sq]

/-- **Equality case**: six exact lines are equiangular with `|u_a · u_b|² = 1/5`. -/
theorem tight_equiangular (u : Fin 6 → Fin 3 → ℝ) (hunit : ∀ a, ∑ i, u a i ^ 2 = 1)
    (hu : PairHessianExact u) (a b : Fin 6) (hab : a ≠ b) :
    (∑ i, u a i * u b i) ^ 2 = 1 / 5 := by
  set P : Fin 3 → Fin 3 → ℝ := fun p q => u b p * u b q
  set I : Fin 3 → Fin 3 → ℝ := fun p q => kd p q
  have hPs : Sym3 P := fun i j => by simp [P]; ring
  have hIs : Sym3 I := fun i j => by simp [I, kd, eq_comm]
  have hub : ∑ i, u b i * u b i = 1 := by simpa [sq] using hunit b
  have trP : tr3 P = 1 := by simpa [tr3, P] using hub
  have trI : tr3 I = 3 := by simp [tr3, I, kd]
  have trPP : trm3 P P = 1 := by
    have : trm3 P P = (∑ i, u b i * u b i) * (∑ j, u b j * u b j) := by
      rw [Finset.sum_mul_sum]; unfold trm3
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [P]; ring
    rw [this, hub]; ring
  have trPI : trm3 P I = 1 := by
    have : trm3 P I = ∑ i, u b i * u b i := by
      unfold trm3; simp [P, I, kd, mul_ite]
    rw [this, hub]
  set x : Fin 6 → ℝ := fun c => (∑ i, u c i * u b i) ^ 2
  have hqP : ∀ c, shellQuad (u c) P = x c := fun c => shellQuad_outer _ _
  have hqI : ∀ c, shellQuad (u c) I = 1 := fun c => by rw [shellQuad_id, hunit]
  have h1 := hu P I hPs hIs
  have h2 := hu P P hPs hPs
  simp only [hqP, hqI, trP, trI, trPP, trPI, mul_one] at h1 h2
  push_cast at h1 h2
  have hs1 : ∑ c, x c = 2 := by linarith
  have hs2 : ∑ c, x c * x c = 6 / 5 := by linarith
  have hxb : x b = 1 := by simp [x, hub]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hxb] at hs1 hs2
  have hcard : (Finset.univ.erase b).card = 5 := by simp
  have hz : ∑ c ∈ Finset.univ.erase b, (x c - 1 / 5) ^ 2 = 0 := by
    have : ∑ c ∈ Finset.univ.erase b, (x c - 1 / 5) ^ 2
        = ∑ c ∈ Finset.univ.erase b, x c * x c - 2 / 5 * ∑ c ∈ Finset.univ.erase b, x c
          + (Finset.univ.erase b).card * (1 / 25) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by push_cast; ring
    rw [this, hcard]; linarith
  have hmem : a ∈ Finset.univ.erase b := by simp [hab]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg (x c - 1 / 5))).mp hz a hmem
  have : x a = 1 / 5 := by nlinarith
  simpa [x] using this



lemma shellQuad_mul (v : Fin 3 → ℝ) (S T : Fin 3 → Fin 3 → ℝ) :
    shellQuad v S * shellQuad v T = ∑ i, ∑ j, ∑ k, ∑ l, (v i * v j * v k * v l) * (S i j * T k l) := by
  unfold shellQuad
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

lemma sum_swap4 {m : ℕ} (F : Fin m → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, F a i j k l = ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, F a i j k l := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

/-- Converse: the isotropic fourth moment gives Hessian exactness. -/
theorem hessian_of_fourth {m : ℕ} (u : Fin m → Fin 3 → ℝ)
    (h4 : ∀ i j k l, (1 / (m:ℝ)) * ∑ a, u a i * u a j * u a k * u a l
      = (kd i j * kd k l + kd i k * kd j l + kd i l * kd j k) / 15) :
    PairHessianExact u := by
  intro S T _ hT
  simp_rw [shellQuad_mul]
  rw [sum_swap4]
  have hL : (1 / (m:ℝ)) * ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, u a i * u a j * u a k * u a l * (S i j * T k l)
      = ∑ i, ∑ j, ∑ k, ∑ l, (1 / (m:ℝ)) * ∑ a, u a i * u a j * u a k * u a l * (S i j * T k l) := by
    simp_rw [Finset.mul_sum]
  have : ∀ i j k l, (1 / (m:ℝ)) * ∑ a, u a i * u a j * u a k * u a l * (S i j * T k l)
      = (kd i j * kd k l + kd i k * kd j l + kd i l * kd j k) / 15 * (S i j * T k l) := by
    intro i j k l; rw [← h4, ← Finset.sum_mul, mul_assoc]
  rw [hL]; simp_rw [this]
  have h10 := hT 1 0
  have h20 := hT 2 0
  have h21 := hT 2 1
  simp [Fin.sum_univ_three, kd, tr3, trm3, h10, h20, h21]
  ring

/-- Unnormalized icosahedral lines. -/
def icoW (φ : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, φ], ![0, 1, -φ], ![1, φ, 0], ![1, -φ, 0], ![φ, 0, 1], ![-φ, 0, 1]]

/-- Fourth moments of the six icosahedral lines `(0, 1, ±φ)` and cyclic permutations. -/
theorem ico_fourth (φ : ℝ) (hφ : φ ^ 2 = φ + 1) (i j k l : Fin 3) :
    ∑ a, icoW φ a i * icoW φ a j * icoW φ a k * icoW φ a l
      = 2 * (φ + 2) ^ 2 / 5 * (kd i j * kd k l + kd i k * kd j l + kd i l * kd j k) := by
  have h3 : φ ^ 3 = 2 * φ + 1 := by nlinarith [hφ]
  have h4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [hφ]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [icoW, kd, Fin.sum_univ_succ] <;> ring_nf <;> linarith [hφ, h3, h4]

theorem ico_unit (φ : ℝ) (hφ : φ ^ 2 = φ + 1) (a : Fin 6) :
    ∑ i, icoW φ a i ^ 2 = φ + 2 := by
  fin_cases a <;> simp [icoW, Fin.sum_univ_succ] <;> linarith [hφ]

/-- **The bound is attained**: the six icosahedral lines are an exact Hessian cubature, so `N_min = 12`. -/
theorem ico_exact : ∃ u : Fin 6 → Fin 3 → ℝ, (∀ a, ∑ i, u a i ^ 2 = 1) ∧ PairHessianExact u := by
  set φ : ℝ := (1 + √5) / 2
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : φ ^ 2 = φ + 1 := by simp only [φ]; nlinarith [h5]
  have hn : 0 < φ + 2 := by have := Real.sqrt_nonneg 5; simp only [φ]; linarith
  set s := √(φ + 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hn
  have hs2 : s ^ 2 = φ + 2 := Real.sq_sqrt hn.le
  refine ⟨fun a i => icoW φ a i / s, fun a => ?_, hessian_of_fourth _ fun i j k l => ?_⟩
  · simp only [div_pow, ← Finset.sum_div, ico_unit φ hφ, hs2]; exact div_self hn.ne'
  · have hsum : ∑ a, icoW φ a i / s * (icoW φ a j / s) * (icoW φ a k / s) * (icoW φ a l / s)
        = (∑ a, icoW φ a i * icoW φ a j * icoW φ a k * icoW φ a l) / (s ^ 2) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by field_simp
    rw [hsum, ico_fourth φ hφ, hs2]
    push_cast
    field_simp
    ring

/-- **Carrier return subgroup**: an additive subgroup of the action line whose least positive element is `A_*` equals `A_* ℤ`. -/
theorem return_subgroup (R : AddSubgroup ℝ) {A : ℝ} (hA : 0 < A) (hAR : A ∈ R)
    (hleast : ∀ B ∈ R, 0 < B → A ≤ B) : R = AddSubgroup.zmultiples A :=
  (AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos
    ⟨⟨hAR, hA⟩, fun B hB => hleast B hB.1 hB.2⟩).symm

/-- Same conclusion from the resolved-action descent (every return is `n A_*`). -/
theorem return_subgroup_descent (R : AddSubgroup ℝ) {A : ℝ} (hAR : A ∈ R)
    (hdesc : ∀ B ∈ R, ∃ n : ℤ, B = n * A) : R = AddSubgroup.zmultiples A := by
  apply le_antisymm
  · intro B hB
    obtain ⟨n, rfl⟩ := hdesc B hB
    exact ⟨n, by simp [zsmul_eq_mul]⟩
  · exact AddSubgroup.zmultiples_le_of_mem hAR

/-- The action circle `𝔸 / R ≃ ℝ / A_* ℤ`. -/
noncomputable def returnCircle (R : AddSubgroup ℝ) {A : ℝ} (h : R = AddSubgroup.zmultiples A) :
    (ℝ ⧸ R) ≃+ AddCircle A := QuotientAddGroup.quotientAddEquivOfEq h

/-- `sin(π/10) = (√5 - 1)/4`. -/
theorem sin_pi_div_ten : sin (π / 10) = (√5 - 1) / 4 := by
  have h1 : sin (π / 10) = cos (2 * (π / 5)) := by
    rw [← cos_pi_div_two_sub]; congr 1; ring
  rw [h1, cos_two_mul, cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  nlinarith [h5]

/-- **Decagon circumradius** `R₁₀ = r₀ / (2 sin(π/10)) = r₀ φ`. -/
theorem decagon_circumradius (r₀ : ℝ) : r₀ / (2 * sin (π / 10)) = r₀ * ((1 + √5) / 2) := by
  rw [sin_pi_div_ten]
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hpos : √5 - 1 ≠ 0 := by
    have : (2:ℝ) < √5 := by rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [div_eq_iff (by positivity)]
  linear_combination (-r₀ / 4) * h5

/-- **Caliper ratio** `r_c / r₀ = 2φ = 1 + √5`. -/
theorem caliper_ratio {r₀ : ℝ} (h : r₀ ≠ 0) :
    2 * (r₀ / (2 * sin (π / 10))) / r₀ = 1 + √5 := by
  rw [decagon_circumradius]; field_simp

/-- **Primitive-axis decagonal shell**: the two antipodal `C₅` orbits project to the ten angles `θ + mπ/5`. -/
theorem decagon_angles (θ : ℝ) :
    (Set.range fun k : Fin 5 => ((θ + 2 * π * k / 5 : ℝ) : Real.Angle)) ∪
      (Set.range fun k : Fin 5 => ((θ + π + 2 * π * k / 5 : ℝ) : Real.Angle))
      = Set.range fun m : Fin 10 => ((θ + m * π / 5 : ℝ) : Real.Angle) := by
  have e0 : ∀ a b : ℝ, a = b → (a : Real.Angle) = b := fun a b h => by rw [h]
  have e1 : ∀ a b : ℝ, a = b + 2 * π → (a : Real.Angle) = b := fun a b h => by
    rw [h, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  have e2 : ∀ a b : ℝ, b = a + 2 * π → (a : Real.Angle) = b := fun a b h => (e1 b a h).symm
  ext x; constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> fin_cases k
    · exact ⟨0, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨2, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨4, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨6, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨8, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨5, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨7, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨9, e0 _ _ (by simp <;> ring)⟩
    · exact ⟨1, e2 _ _ (by simp <;> ring)⟩
    · exact ⟨3, e2 _ _ (by simp <;> ring)⟩
  · rintro ⟨m, rfl⟩
    fin_cases m
    · exact Or.inl ⟨0, e0 _ _ (by simp <;> ring)⟩
    · exact Or.inr ⟨3, e1 _ _ (by simp <;> ring)⟩
    · exact Or.inl ⟨1, e0 _ _ (by simp <;> ring)⟩
    · exact Or.inr ⟨4, e1 _ _ (by simp <;> ring)⟩
    · exact Or.inl ⟨2, e0 _ _ (by simp <;> ring)⟩
    · exact Or.inr ⟨0, e0 _ _ (by simp <;> ring)⟩
    · exact Or.inl ⟨3, e0 _ _ (by simp <;> ring)⟩
    · exact Or.inr ⟨1, e0 _ _ (by simp <;> ring)⟩
    · exact Or.inl ⟨4, e0 _ _ (by simp <;> ring)⟩
    · exact Or.inr ⟨2, e0 _ _ (by simp <;> ring)⟩

/-- **Normalized scale-Haar depth**: gluing additivity, scale invariance and the normalization of the dilation generator force `D(a, b) = log(b/a)`. -/
theorem scale_haar_unique (D : ℝ → ℝ → ℝ)
    (hglue : ∀ a b c, 0 < a → 0 < b → 0 < c → D a c = D a b + D b c)
    (hinv : ∀ l a b, 0 < l → 0 < a → 0 < b → D (l * a) (l * b) = D a b)
    (hcont : ContinuousOn (D 1) (Set.Ioi 0)) (hnorm : HasDerivAt (D 1) 1 1) :
    ∀ a b, 0 < a → 0 < b → D a b = log (b / a) := by
  set g : ℝ → ℝ := fun x => D 1 (exp x)
  have hadd : ∀ x y, g (x + y) = g x + g y := fun x y => by
    simp only [g]
    rw [exp_add, hglue 1 (exp x) (exp x * exp y) one_pos (exp_pos x) (by positivity)]
    congr 1
    have := hinv (exp x) 1 (exp y) (exp_pos x) one_pos (exp_pos y)
    rwa [mul_one] at this
  have hgc : Continuous g :=
    hcont.comp_continuous continuous_exp (fun x => exp_pos x)
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g hadd
  have hlin : ∀ x, g x = x * g 1 := fun x => by
    have := map_real_smul G hgc x 1
    simpa [G, smul_eq_mul] using this
  have hd1 : HasDerivAt g (1 * exp 0) 0 := by
    have hn : HasDerivAt (D 1) 1 (exp 0) := by rw [exp_zero]; exact hnorm
    exact hn.comp 0 (hasDerivAt_exp 0)
  have hd2 : HasDerivAt g (g 1) 0 := by
    have : g = fun x => x * g 1 := funext hlin
    rw [this]; simpa using (hasDerivAt_id 0).mul_const (g 1)
  have hg1 : g 1 = 1 := by
    have := hd2.unique hd1; simpa using this
  have hD1 : ∀ t, 0 < t → D 1 t = log t := fun t ht => by
    have := hlin (log t); simp only [g, exp_log ht, hg1, mul_one] at this; exact this
  intro a b ha hb
  have := hinv a 1 (b / a) ha one_pos (div_pos hb ha)
  rw [mul_one, mul_div_cancel₀ _ ha.ne'] at this
  rw [this, hD1 _ (div_pos hb ha)]

/-- **Packing depth** `∫_{r₀}^{(1+√5) r₀} dr/r = log(1 + √5)`. -/
theorem packing_depth {r₀ : ℝ} (h : 0 < r₀) :
    ∫ r in r₀..(1 + √5) * r₀, r⁻¹ = log (1 + √5) := by
  have hc : 0 < (1 + √5) * r₀ := by positivity
  rw [integral_inv_of_pos h hc, mul_div_assoc, div_self h.ne', mul_one]


/-- **Maxwell master-response syzygy**: with `c = Z/μ`, `ε = μ/Z²`, `Y = Z⁻¹`, `4πK_e = Z²/μ`. -/
theorem maxwell_syzygy {μ Z : ℝ} (hμ : μ ≠ 0) (hZ : Z ≠ 0) :
    (Z / μ) ^ 2 * μ * (μ / Z ^ 2) = 1 ∧ Z⁻¹ * Z = 1 ∧
    4 * π * (Z ^ 2 / (4 * π * μ)) = μ * (Z / μ) ^ 2 ∧
    4 * π * (Z ^ 2 / (4 * π * μ)) * (μ / Z ^ 2) = 1 := by
  have hπ : π ≠ 0 := pi_ne_zero
  refine ⟨?_, inv_mul_cancel₀ hZ, ?_, ?_⟩ <;> field_simp

/-- **Modal form of the two static force laws.** -/
theorem static_force_laws {k R c α M m r μ Q₁ Q₂ : ℝ} (hr : r ≠ 0) :
    (k * c ^ 2 * α ^ 2 * R) * M * m / r ^ 2 = k * R * ((M * c * α) * (m * c * α)) / r ^ 2 ∧
    (μ * c ^ 2 / (4 * π)) * Q₁ * Q₂ / r ^ 2 = μ * ((Q₁ * c) * (Q₂ * c)) / (4 * π * r ^ 2) := by
  have hπ : π ≠ 0 := pi_ne_zero
  constructor
  · ring
  · field_simp

/-- **Torsional causal-cell chain**: `ℓ_ap = κ_tor⁻¹`, `J_* = ℓ_ap² = L_cell²/c⁴`. -/
theorem torsional_chain {c L : ℝ} (hc : c ≠ 0) (hL : L ≠ 0) :
    let κ := c ^ 2 / L
    let ℓ := κ⁻¹
    ℓ ^ 2 = κ⁻¹ ^ 2 ∧ ℓ ^ 2 = L ^ 2 / c ^ 4 := by
  intro κ ℓ
  refine ⟨rfl, ?_⟩
  simp only [ℓ, κ, inv_div]; field_simp

/-- **Localized action representation**: every phase ratio is invariant. -/
theorem localized_phase_invariance {D S E ħ : ℝ} (hD : D ≠ 0) :
    (D * S) / (D * ħ) = S / ħ ∧ (D * E) / (D * ħ) = E / ħ :=
  ⟨mul_div_mul_left _ _ hD, mul_div_mul_left _ _ hD⟩

/-- **Primitive residue identities** with `N_g = 1/4`, `N_Δ = 1/(4π)`. -/
theorem primitive_residues {NC : ℝ} (hNC : 0 < NC) :
    let Ng : ℝ := 1 / 4
    let ND : ℝ := 1 / (4 * π)
    let KZ := √NC
    let Y0 := Ng * ND / NC
    let αp := Ng * ND / √NC
    αp = KZ * Y0 ∧ 16 * π * KZ * αp = 1 ∧ KZ⁻¹ * αp = Y0 := by
  intro Ng ND KZ Y0 αp
  have hs : 0 < √NC := sqrt_pos.mpr hNC
  have hss : √NC * √NC = NC := mul_self_sqrt hNC.le
  have hπ : π ≠ 0 := pi_ne_zero
  simp only [Ng, ND, KZ, Y0, αp]
  have kd_key : NC = √NC ^ 2 := (sq_sqrt hNC.le).symm
  generalize √NC = s at *
  subst kd_key
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Vacuum action-cell syzygies.** In the carrier-ruler chart `ħ = L²/c⁴`, `ℓ_UV = √ħ`,
`E_* = c ℓ_UV`, `ρ_vac = 1/(2π c L²)`, the quadratic cell weight `ν = ρ_vac ℓ_UV³ / E_*`
and the quartic coupling `λ = ħ_ch ρ_vac / (2 S_ret)` with `ħ_ch = ħ / S_ret`. -/
theorem vacuum_cell_syzygies {c L G S : ℝ} (hc : 0 < c) (hL : 0 < L) :
    let ħ := L ^ 2 / c ^ 4
    let ℓ := √ħ
    let E := c * ℓ
    let ρ := 1 / (2 * π * c * L ^ 2)
    let Λ := 8 * π * G * ρ / c ^ 4
    let ν := ρ * ℓ ^ 3 / E
    let lam := (ħ / S) * ρ / (2 * S)
    L = c ^ 2 * ℓ ∧ E = 2 * π * ρ * L ^ 3 ∧ E ^ 2 * ρ = 1 / (2 * π * c ^ 3) ∧
    ν = 1 / (2 * π * c ^ 6) ∧
    ν * lam = 1 / (8 * π ^ 2 * c ^ 11 * S ^ 2) ∧ Λ * E ^ 2 = 4 * G / c ^ 7 := by
  intro ħ ℓ E ρ Λ ν lam
  have hπ : π ≠ 0 := pi_ne_zero
  have hℓ : ℓ = L / c ^ 2 := by
    simp only [ℓ, ħ]
    rw [show L ^ 2 / c ^ 4 = (L / c ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  have hc0 := hc.ne'
  have hL0 := hL.ne'
  simp only [E, ρ, Λ, ν, lam, ħ, hℓ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end QEG.PaperV
