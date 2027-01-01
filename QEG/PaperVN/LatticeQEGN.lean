module

public import QEG.PaperV.Quasilocality

/-!
# The windowed fixed-connectivity QEG interaction on `ℤ³` (Paper V, Thm 14.11, Prop 14.13)

The fixed-connectivity complex is tiled by the cells `x ∈ ℤ³`; each cell carries its strain oscillators and the
three edge phases `a_{(x,j)}` of the edges leaving it in the positive directions, so a plaquette of the
directions `j, k` meets the cells `x, x + e_j, x + e_k`.  Restricting every oscillator to a finite occupation and
every edge to a finite flux makes the site space a finite window `W` (eq. `qeguvretainedspectralwindow`).

* The terms of Supp. Def. `qeguvconcretefixedhamiltonian` are of three types (`TermType`): on-cell (strain
  oscillators, quartic, electric term of the attached edges), nearest-neighbour (incidence comparison across the
  edge `(x, j)`), plaquette (Wilson term of `(x, j, k)`); on the window each is a Hermitian matrix, embedded in the
  local algebra of its support by the quasilocal net of finite-dimensional windows (`WindowNet`, CITED).
* `Phi`: the interaction `Φ(X) = Σ` of the terms whose support is `X`; it is local, self-adjoint (`mem_loc`,
  `Phi_sa`) and defines a quantum lattice system (`qls`).
* `finiteRange`: nonzero terms have `L¹` diameter `≤ 2`, at most `3` sites and norm `≤ 39 M₀`, and at most `52`
  of them meet a site; `M₀` is the sum of the norms of the finitely many base terms (translation covariance).
* `expSummable`: `Σ_y e^{−μ|x − y|₁} ≤ ((1 + e^{−μ})/(1 − e^{−μ}))³`.
* `causal_locality`, `thermodynamic_limit`: the cited Lieb–Robinson and thermodynamic-limit theorems then give
  Thm 14.11 and Prop 14.13 with constants independent of the region; `stability`: `‖H_Λ‖ ≤ C₀|Λ|`.
-/

@[expose] public section

namespace QEG.PaperVN.LatticeQEG

open QEG.Cited QEG.PaperV Filter Topology

/-- The cells of the fixed-connectivity complex. -/
abbrev Site := Fin 3 → ℤ

/-- The unit step in direction `j`. -/
def e (j : Fin 3) : Site := Pi.single j 1

/-- The term types. -/
inductive TermType
  | cell
  | link (j : Fin 3)
  | plaq (j k : Fin 3)
  deriving DecidableEq, Fintype

/-- The support of a term. -/
def supp : Site → TermType → Finset Site
  | x, .cell => {x}
  | x, .link j => {x, x + e j}
  | x, .plaq j k => {x, x + e j, x + e k}

/-- The `L¹` (graph) distance of `ℤ³`. -/
noncomputable def dist (x y : Site) : ℝ := ∑ i, |((x i : ℝ) - y i)|

variable {W : Type} [Fintype W] [DecidableEq W]
variable {A : Type} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
  [CompleteSpace A]

/-- The translate of a support. -/
def shift (x : Site) (X : Finset Site) : Finset Site := X.image (· + x)

theorem supp_shift (x : Site) (t : TermType) : shift x (supp 0 t) = supp x t := by
  cases t <;> simp [shift, supp, Finset.image_insert, add_comm]

/-- **The quasilocal net of finite-dimensional windows** (CITED: the infinite tensor product of the site
matrix algebras `M_W(ℂ)` over `ℤ³`, with its translation automorphisms): local algebras, isotone and commuting on
disjoint supports, with dense union; the window matrix algebra of each base support `supp 0 t` embedded in its
local algebra; translations carrying `𝔄(X)` onto `𝔄(X + x)`. -/
structure WindowNet (W : Type) [Fintype W] [DecidableEq W] (A : Type) [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] where
  loc : Finset Site → StarSubalgebra ℂ A
  loc_mono : ∀ {X Y}, X ⊆ Y → loc X ≤ loc Y
  loc_comm : ∀ {X Y a b}, Disjoint X Y → a ∈ loc X → b ∈ loc Y → a * b = b * a
  dense : Dense (⋃ X, (loc X : Set A))
  ι : ∀ t : TermType, Matrix (↥(supp 0 t) → W) (↥(supp 0 t) → W) ℂ →⋆ₐ[ℂ] A
  ι_loc : ∀ t m, ι t m ∈ loc (supp 0 t)
  τ : Site → A ≃⋆ₐ[ℂ] A
  τ_loc : ∀ x X a, a ∈ loc X → τ x a ∈ loc (shift x X)
  τ_norm : ∀ x a, ‖τ x a‖ = ‖a‖

/-- The windowed terms of Def. `qeguvconcretefixedhamiltonian`: one Hermitian window matrix per term type, on
the windows of the sites of its base support. -/
structure Terms (W : Type) [Fintype W] [DecidableEq W] where
  h : ∀ t : TermType, Matrix (↥(supp 0 t) → W) (↥(supp 0 t) → W) ℂ
  herm : ∀ t, (h t).IsHermitian

variable (N : WindowNet W A) (T : Terms W)

/-- The term of type `t` at `x`: the translate of the embedded base term. -/
def term (x : Site) (t : TermType) : A := N.τ x (N.ι t (T.h t))

/-- The interaction: the sum of the terms supported exactly on `X`. -/
noncomputable def Phi (X : Finset Site) : A := by
  classical exact ∑ x ∈ X, ∑ t : TermType, if supp x t = X then term N T x t else 0

theorem term_sa (x : Site) (t : TermType) : star (term N T x t) = term N T x t := by
  unfold term; rw [← map_star, ← map_star, Matrix.star_eq_conjTranspose, (T.herm t).eq]

theorem term_loc (x : Site) (t : TermType) : term N T x t ∈ N.loc (supp x t) := by
  rw [← supp_shift]; exact N.τ_loc x _ _ (N.ι_loc t _)

theorem term_norm (x : Site) (t : TermType) : ‖term N T x t‖ = ‖N.ι t (T.h t)‖ := N.τ_norm _ _

theorem mem_loc (X : Finset Site) : Phi N T X ∈ N.loc X := by
  classical
  unfold Phi
  refine Subalgebra.sum_mem _ fun x _ => Subalgebra.sum_mem _ fun t _ => ?_
  split_ifs with h
  · have := term_loc N T x t; rw [h] at this; exact this
  · exact Subalgebra.zero_mem _

theorem Phi_sa (X : Finset Site) : star (Phi N T X) = Phi N T X := by
  classical
  unfold Phi
  rw [star_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_sum]; refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [term_sa]

theorem dist_nonneg (x y : Site) : 0 ≤ dist x y := Finset.sum_nonneg fun i _ => abs_nonneg _

theorem dist_comm (x y : Site) : dist x y = dist y x := by
  unfold dist; congr 1; funext i; rw [abs_sub_comm]

theorem dist_triangle (x y z : Site) : dist x z ≤ dist x y + dist y z := by
  unfold dist; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

/-- The windowed fixed-connectivity interaction as a quantum lattice system. -/
noncomputable def qls : QLS Site A where
  dist := dist
  dist_nonneg := dist_nonneg
  dist_comm := dist_comm
  dist_triangle := dist_triangle
  loc := N.loc
  loc_mono := N.loc_mono
  loc_comm := N.loc_comm
  Φ := Phi N T
  Φ_mem := mem_loc N T
  Φ_sa := Phi_sa N T

/-! ### Finite range -/

theorem Phi_ne {X : Finset Site} (h : Phi N T X ≠ 0) : ∃ x t, supp x t = X := by
  classical
  by_contra hc; push_neg at hc
  apply h; unfold Phi
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun t _ => by rw [if_neg (hc x t)]

theorem supp_card (x : Site) (t : TermType) : (supp x t).card ≤ 3 := by
  cases t with
  | cell => simp [supp]
  | link j => exact (Finset.card_insert_le _ _).trans (by simp)
  | plaq j k =>
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

/-- The `L¹` size of a step. -/
noncomputable def norm1 (u : Site) : ℝ := ∑ i, |(u i : ℝ)|

theorem norm1_e (j : Fin 3) : norm1 (e j) = 1 := by
  unfold norm1 e; fin_cases j <;> simp [Fin.sum_univ_three, Pi.single_apply]

theorem dist_add (x u v : Site) : dist (x + u) (x + v) ≤ norm1 u + norm1 v := by
  unfold dist norm1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  rw [show (x i : ℝ) + u i - (x i + v i) = u i - v i by ring]
  exact abs_sub _ _

theorem supp_offsets (x : Site) (t : TermType) : ∀ a ∈ supp x t, ∃ u, a = x + u ∧ norm1 u ≤ 1 := by
  intro a ha
  cases t with
  | cell => simp [supp] at ha; exact ⟨0, by simp [ha], by simp [norm1]⟩
  | link j =>
    simp [supp] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by simp, by simp [norm1]⟩
    · exact ⟨e j, rfl, (norm1_e j).le⟩
  | plaq j k =>
    simp [supp] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, by simp, by simp [norm1]⟩
    · exact ⟨e j, rfl, (norm1_e j).le⟩
    · exact ⟨e k, rfl, (norm1_e k).le⟩

theorem supp_pair (x : Site) (t : TermType) : ∀ a ∈ supp x t, ∀ b ∈ supp x t, dist a b ≤ 2 := by
  intro a ha b hb
  obtain ⟨u, rfl, hu⟩ := supp_offsets x t a ha
  obtain ⟨v, rfl, hv⟩ := supp_offsets x t b hb
  linarith [dist_add x u v]

theorem diam_supp (x : Site) (t : TermType) : (qls N T).diam (supp x t) ≤ 2 := by
  unfold QLS.diam
  have : ((supp x t ×ˢ supp x t).sup fun q => ((qls N T).dist q.1 q.2).toNNReal) ≤ (2 : ℝ).toNNReal := by
    refine Finset.sup_le fun q hq => Real.toNNReal_le_toNNReal ?_
    rw [Finset.mem_product] at hq
    exact supp_pair x t _ hq.1 _ hq.2
  calc (((supp x t ×ˢ supp x t).sup fun q => ((qls N T).dist q.1 q.2).toNNReal : NNReal) : ℝ)
      ≤ ((2 : ℝ).toNNReal : ℝ) := by exact_mod_cast this
    _ = 2 := Real.coe_toNNReal _ (by norm_num)

/-- The sum of the norms of the base terms. -/
noncomputable def M0 : ℝ := ∑ t : TermType, ‖N.ι t (T.h t)‖

theorem term_le (x : Site) (t : TermType) : ‖term N T x t‖ ≤ M0 N T := by
  rw [term_norm]
  exact Finset.single_le_sum (f := fun t => ‖N.ι t (T.h t)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ t)

theorem Phi_norm (X : Finset Site) : ‖Phi N T X‖ ≤ 3 * Fintype.card TermType * M0 N T := by
  classical
  have hM0 : 0 ≤ M0 N T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h : Phi N T X = 0
  · rw [h, norm_zero]; positivity
  obtain ⟨x0, t0, hX⟩ := Phi_ne N T h
  have hc : (X.card : ℝ) ≤ 3 := by rw [← hX]; exact_mod_cast supp_card x0 t0
  unfold Phi
  calc ‖∑ x ∈ X, ∑ t : TermType, if supp x t = X then term N T x t else 0‖
      ≤ ∑ x ∈ X, ∑ t : TermType, M0 N T := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun t _ => ?_))
        split_ifs
        · exact term_le N T x t
        · rw [norm_zero]; exact hM0
    _ = X.card * (Fintype.card TermType * M0 N T) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 3 * (Fintype.card TermType * M0 N T) := by gcongr
    _ = _ := by ring

/-- The offsets of the base points of the terms meeting a site. -/
def off : Option (Fin 3) → Site
  | none => 0
  | some j => e j

/-- The candidate supports meeting `x`. -/
noncomputable def cand (x : Site) : Finset (Finset Site) :=
  (Finset.univ : Finset (Option (Fin 3) × TermType)).image fun p => supp (x - off p.1) p.2

theorem mem_cand {x y : Site} {t : TermType} (h : x ∈ supp y t) : supp y t ∈ cand x := by
  unfold cand
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  cases t with
  | cell => simp [supp] at h; exact ⟨none, .cell, by simp [off, h]⟩
  | link j =>
    simp [supp] at h
    rcases h with rfl | rfl
    · exact ⟨none, .link j, by simp [off]⟩
    · exact ⟨some j, .link j, by simp [off]⟩
  | plaq j k =>
    simp [supp] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨none, .plaq j k, by simp [off]⟩
    · exact ⟨some j, .plaq j k, by simp [off]⟩
    · exact ⟨some k, .plaq j k, by simp [off]⟩

theorem card_cand (x : Site) : (cand x).card ≤ 4 * Fintype.card TermType := by
  unfold cand
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ, Fintype.card_option]

/-- **Finite range** of the windowed interaction. -/
theorem finiteRange : FiniteRange (qls N T) 2 (3 * Fintype.card TermType * M0 N T) 3
    (4 * Fintype.card TermType) := by
  classical
  refine ⟨fun X hX => ?_, fun X hX => ?_, Phi_norm N T, fun x F hF => ?_⟩
  · obtain ⟨y, t, rfl⟩ := Phi_ne N T hX; exact diam_supp N T y t
  · obtain ⟨y, t, rfl⟩ := Phi_ne N T hX; exact supp_card y t
  · have hsub : F ⊆ cand x := by
      intro X hX
      obtain ⟨hx, hne⟩ := hF X hX
      obtain ⟨y, t, rfl⟩ := Phi_ne N T hne
      exact mem_cand hx
    exact (Finset.card_le_card hsub).trans (card_cand x)

/-! ### Exponential summability, causal locality, thermodynamic limit, stability -/

/-- `Σ_{n ∈ ℤ} e^{−μ|n|} = (1 + e^{−μ})/(1 − e^{−μ})`. -/
theorem hasSum_exp_abs {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun n : ℤ => Real.exp (-μ * |(n : ℝ)|)) ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) := by
  set q := Real.exp (-μ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    have := Real.exp_lt_exp.2 (show -μ < 0 by linarith); rw [Real.exp_zero] at this; exact this
  have hpow : ∀ n : ℕ, Real.exp (-μ * n) = q ^ n := fun n => by
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have hf1 : (fun n : ℕ => Real.exp (-μ * |((n : ℤ) : ℝ)|)) = fun n => q ^ n := by
    funext n
    rw [show |(((n : ℤ)) : ℝ)| = (n : ℝ) by push_cast; exact abs_of_nonneg (by positivity)]
    exact hpow n
  have hf2 : (fun n : ℕ => Real.exp (-μ * |(((-((n : ℤ) + 1)) : ℤ) : ℝ)|)) = fun n => q * q ^ n := by
    funext n
    have : |(((-((n : ℤ) + 1)) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
    rw [this, hpow, pow_succ]; ring
  have h1 : HasSum (fun n : ℕ => Real.exp (-μ * |((n : ℤ) : ℝ)|)) (1 - q)⁻¹ := by
    rw [hf1]; exact hasSum_geometric_of_lt_one hq0 hq1
  have h2 : HasSum (fun n : ℕ => Real.exp (-μ * |(((-((n : ℤ) + 1)) : ℤ) : ℝ)|)) (q * (1 - q)⁻¹) := by
    rw [hf2]; exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have h3 : HasSum (fun n : ℤ => Real.exp (-μ * |(n : ℝ)|)) ((1 - q)⁻¹ + q * (1 - q)⁻¹) :=
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-μ * |(n : ℝ)|)) h1 h2
  have e : (1 - q)⁻¹ + q * (1 - q)⁻¹ = (1 + q) / (1 - q) := by rw [div_eq_mul_inv]; ring
  rw [e] at h3; exact h3

theorem sum_shift_le {μ : ℝ} (hμ : 0 < μ) (a : ℤ) (S : Finset ℤ) :
    ∑ n ∈ S, Real.exp (-μ * |((a : ℝ) - n)|) ≤ (1 + Real.exp (-μ)) / (1 - Real.exp (-μ)) := by
  have hinj : Set.InjOn (fun n : ℤ => n - a) S := fun x _ y _ h => by simpa using h
  have e : ∑ n ∈ S, Real.exp (-μ * |((a : ℝ) - n)|) =
      ∑ m ∈ S.image (fun n : ℤ => n - a), Real.exp (-μ * |(m : ℝ)|) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2; push_cast; rw [abs_sub_comm]
  rw [e]
  exact sum_le_hasSum _ (fun _ _ => (Real.exp_pos _).le) (hasSum_exp_abs hμ)

/-- **Exponential summability** of `ℤ³` with the `L¹` distance. -/
theorem expSummable {μ : ℝ} (hμ : 0 < μ) :
    (qls N T).ExpSummable μ (((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ 3) := by
  classical
  intro x F
  set g := fun (i : Fin 3) (n : ℤ) => Real.exp (-μ * |((x i : ℝ) - n)|)
  have hprod : ∀ y : Site, Real.exp (-μ * (qls N T).dist x y) = ∏ i, g i (y i) := by
    intro y
    show Real.exp (-μ * dist x y) = _
    unfold dist; rw [Finset.mul_sum, Real.exp_sum]
  have hsub : F ⊆ Fintype.piFinset fun i => F.image (· i) := by
    intro y hy; rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_image_of_mem _ hy
  calc ∑ y ∈ F, Real.exp (-μ * (qls N T).dist x y) = ∑ y ∈ F, ∏ i, g i (y i) := by simp_rw [hprod]
    _ ≤ ∑ y ∈ Fintype.piFinset (fun i => F.image (· i)), ∏ i, g i (y i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    _ = ∏ i, ∑ n ∈ F.image (· i), g i n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : Fin 3, (1 + Real.exp (-μ)) / (1 - Real.exp (-μ)) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun i _ => sum_shift_le hμ (x i) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Thm 14.11** (uniform causal locality): for bounded observables on disjoint finite sets, the Lieb–Robinson
bound holds with `C = 2`, `v_LR = 2·(4K)·3·(3K M₀)e^{2μ}/μ`, `K = |TermType|`, independent of the region `Λ`. -/
theorem causal_locality (hLR : LiebRobinson) {μ : ℝ} (hμ : 0 < μ) (Λ X Y : Finset Site) (a b : A) (t d : ℝ)
    (hXY : Disjoint X Y) (ha : a ∈ N.loc X) (hb : b ∈ N.loc Y) (hY : Y.Nonempty)
    (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ dist x y) :
    ‖(qls N T).τ Λ t a * b - b * (qls N T).τ Λ t a‖ ≤
      2 * ‖a‖ * ‖b‖ * X.card * Y.card * Real.exp (-μ * (d - 2 * (((4 * Fintype.card TermType : ℕ) : ℝ) *
        (3 : ℕ) * (3 * Fintype.card TermType * M0 N T) * Real.exp (μ * 2)) / μ * |t|)) :=
  uniform_causal_locality hLR (qls N T) hμ (finiteRange N T) Λ X Y a b t d hXY ha hb hY hd

/-- **Prop 14.13** (thermodynamic real-time limit). -/
theorem thermodynamic_limit (hTL : ThermodynamicLimit) {μ : ℝ} (hμ : 0 < μ) :
    ∃ τinf : ℝ → (A ≃⋆ₐ[ℂ] A),
      (∀ s t a, τinf (s + t) a = τinf s (τinf t a)) ∧ (∀ a, τinf 0 a = a) ∧
      (∀ t a, ‖τinf t a‖ = ‖a‖) ∧ (∀ a, Continuous fun t => τinf t a) ∧
      ∀ (X : Finset Site) (a : A), a ∈ N.loc X → ∀ T' : ℝ,
        TendstoUniformlyOn (fun Λ t => (qls N T).τ Λ t a) (fun t => τinf t a) atTop (Set.Icc (-T') T') :=
  thermodynamic_real_time_limit hTL (qls N T) hμ (finiteRange N T) (expSummable N T hμ) N.dense

/-- **Uniform stability** (eq. `qeguvstabilitybound`): `‖H_Λ‖ ≤ C₀|Λ|`, `C₀ = 3K²M₀`, so `H_Λ ≥ −C₀|Λ|`. -/
theorem stability (Λ : Finset Site) :
    ‖(qls N T).H Λ‖ ≤ 3 * (Fintype.card TermType : ℝ) ^ 2 * M0 N T * Λ.card := by
  classical
  have hM0 : 0 ≤ M0 N T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold QLS.H
  set P := (Λ ×ˢ (Finset.univ : Finset TermType)).image fun p => supp p.1 p.2
  have hsplit : ∑ X ∈ Λ.powerset, (qls N T).Φ X = ∑ X ∈ Λ.powerset.filter (· ∈ P), (qls N T).Φ X := by
    refine (Finset.sum_filter_of_ne fun X _ h => ?_).symm
    obtain ⟨y, t, rfl⟩ := Phi_ne N T h
    simp only [P, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
    have hX : supp y t ∈ Λ.powerset := by assumption
    exact ⟨y, t, Finset.mem_powerset.1 hX (by cases t <;> simp [supp]), rfl⟩
  rw [hsplit]
  have hc : ((Λ.powerset.filter (· ∈ P)).card : ℝ) ≤ Λ.card * Fintype.card TermType := by
    have : (Λ.powerset.filter (· ∈ P)).card ≤ P.card :=
      Finset.card_le_card fun X hX => (Finset.mem_filter.1 hX).2
    have h2 : P.card ≤ Λ.card * Fintype.card TermType := by
      refine Finset.card_image_le.trans ?_; simp [Finset.card_univ]
    exact_mod_cast this.trans h2
  calc ‖∑ X ∈ Λ.powerset.filter (· ∈ P), (qls N T).Φ X‖
      ≤ ∑ X ∈ Λ.powerset.filter (· ∈ P), 3 * Fintype.card TermType * M0 N T :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ => Phi_norm N T X)
    _ = (Λ.powerset.filter (· ∈ P)).card * (3 * Fintype.card TermType * M0 N T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Λ.card * Fintype.card TermType) * (3 * Fintype.card TermType * M0 N T) := by gcongr
    _ = _ := by ring

end QEG.PaperVN.LatticeQEG
