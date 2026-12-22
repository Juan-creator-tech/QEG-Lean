module

public import QEG.PaperI.HistoryClause
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Paper I, Lemma «The physical quotient is a manifold» (l. 1448-1468)

`physical_quotient`: let `G` be a smooth field of bilinear forms whose radical `𝒩` has constant rank, invariant along `𝒩`: `ℒ_X G = 0` for every section `X` of `𝒩`. Then near
every point there are coordinates `ψ` in which the leaves of `𝒩` are the levels of the transverse coordinates `tr ∘ ψ`, `G` is basic (it is a form `Ḡ` of the transverse
coordinates and of the transverse components of the increments), and `Ḡ` is a smooth nondegenerate form on the local leaf space.

The proof is the text's: the radical is involutive (`radical_involutive`), hence integrable (Frobenius, cited, as in the text); in the Frobenius coordinates the invariance makes `G`
constant along the leaves, since a section of `𝒩` and the push-forward of a constant field have zero bracket (symmetry of the second derivative). Invariance is required, as in the text, of
the smooth local sections of `𝒩` only (`hinv`).
-/

@[expose] public section

namespace QEG.PaperI.LeafSpace

open Topology Set QEG.PaperI

variable {n k : ℕ}

/-- infinite differentiability -/
abbrev inf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- the radical of a form -/
def rad (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker ((B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))

theorem mem_rad {B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {v : Fin n → ℝ} : v ∈ rad B ↔ ∀ w, B v w = 0 := by
  simp [rad, LinearMap.mem_ker, ContinuousLinearMap.ext_iff]

/-- the directions of the first `k` coordinates -/
def leafDir (hk : k ≤ n) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range fun i : Fin k => Pi.single (Fin.castLE hk i) (1 : ℝ))

/-- the transverse coordinates: the first `k` set to zero -/
noncomputable def tr (k : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n => if (i : ℕ) < k then 0 else ContinuousLinearMap.proj i

theorem tr_apply (a : Fin n → ℝ) (i : Fin n) : tr k a i = if (i : ℕ) < k then 0 else a i := by
  unfold tr; rw [ContinuousLinearMap.pi_apply]; split_ifs <;> simp

theorem tr_tr (a : Fin n → ℝ) : tr k (tr k a) = tr k a := funext fun i => by simp only [tr_apply]; split_ifs <;> rfl

theorem tr_norm (a : Fin n → ℝ) : ‖tr k a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [tr_apply]; split_ifs
    · simp
    · exact norm_le_pi_norm a i

theorem mem_leafDir (hk : k ≤ n) (a : Fin n → ℝ) : a ∈ leafDir hk ↔ tr k a = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      funext j
      rw [tr_apply]
      split_ifs with hj
      · rfl
      · have : j ≠ Fin.castLE hk i := fun e => hj (by rw [e]; exact i.2)
        simp [Pi.single_apply, this]
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul c x _ hx => simp [map_smul, hx]
  · intro h
    have e : a = ∑ i : Fin k, a (Fin.castLE hk i) • Pi.single (Fin.castLE hk i) (1 : ℝ) := by
      funext j
      rw [Finset.sum_apply]
      by_cases hj : (j : ℕ) < k
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
        · have : Fin.castLE hk ⟨j, hj⟩ = j := Fin.ext rfl
          simp [this]
        · intro i _ hi
          have : j ≠ Fin.castLE hk i := fun e => hi (Fin.ext (by have := congrArg Fin.val e; simpa using this.symm))
          simp [Pi.single_apply, this]
        · simp
      · have h0 : a j = 0 := by have := congrFun h j; rwa [tr_apply, if_neg hj] at this
        rw [h0]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        have : j ≠ Fin.castLE hk i := fun e => hj (by rw [e]; exact i.2)
        simp [Pi.single_apply, this]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem sub_tr_mem (hk : k ≤ n) (a : Fin n → ℝ) : a - tr k a ∈ leafDir hk := by
  rw [mem_leafDir, map_sub, tr_tr, sub_self]

/-- **Lemma «The physical quotient is a manifold»** -/
theorem physical_quotient (hF : Cited.Frobenius) (hk : k ≤ n) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (G : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hG : ContDiffOn ℝ inf G U)
    (hsym : ∀ p ∈ U, ∀ u v, G p u v = G p v u)
    (hrank : ∀ p ∈ U, Module.finrank ℝ (rad (G p)) = k)
    (hinv : ∀ (X Y Z : (Fin n → ℝ) → (Fin n → ℝ)) (p : Fin n → ℝ), p ∈ U → ContDiffAt ℝ inf X p → ContDiffAt ℝ inf Y p →
      ContDiffAt ℝ inf Z p → (∀ᶠ q in 𝓝 p, X q ∈ rad (G q)) → lieG G X Y Z p = 0)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ (V : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (Gb : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ inf ψ V ∧ InjOn ψ V ∧ (∀ p ∈ V, (fderiv ℝ ψ p).IsInvertible) ∧
      (∀ p ∈ V, ∀ v, v ∈ rad (G p) ↔ tr k (fderiv ℝ ψ p v) = 0) ∧
      (∀ p ∈ V, ∀ u v, G p u v = Gb (tr k (ψ p)) (tr k (fderiv ℝ ψ p u)) (tr k (fderiv ℝ ψ p v))) ∧
      (∀ p ∈ V, ∀ b, tr k b = b → (∀ b', tr k b' = b' → Gb (tr k (ψ p)) b b' = 0) → b = 0) ∧
      (∀ y ∈ tr k '' (ψ '' V), ∀ b b', Gb y b b' = Gb y b' b) ∧
      (∀ b b', ContDiffOn ℝ inf (fun y => Gb y b b') (tr k '' (ψ '' V))) := by
  classical
  -- integrability (Frobenius), for the smooth sections of the radical
  obtain ⟨W, ψ, hWo, hxW, hWU, hψ, hinvt, hmap⟩ := hF n k hk U G hU hG hrank (by
    intro X Y hXs hYs hX hY p hp
    rw [LinearMap.mem_ker]
    ext v
    have hL := hinv X Y (fun _ => v) p hp hXs.contDiffAt hYs.contDiffAt contDiffAt_const
      (Filter.eventually_of_mem (hU.mem_nhds hp) hX)
    have hYp : (G p) (Y p) = 0 := LinearMap.mem_ker.mp (hY p hp)
    have hev : (fun q => G q (Y q) v) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [show (G q) (Y q) = 0 from LinearMap.mem_ker.mp (hY q hq)]; rfl
    simp only [lieG, hev.fderiv_eq, hYp, ContinuousLinearMap.zero_apply, sub_zero] at hL
    rw [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_sub, neg_eq_zero] at hL
    simpa using hL) x hx
  have hmap' : ∀ p ∈ W, (rad (G p)).map (fderiv ℝ ψ p : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = leafDir hk := hmap
  have hψa : ∀ p ∈ W, ContDiffAt ℝ inf ψ p := fun p hp => hψ.contDiffAt (hWo.mem_nhds hp)
  have hψd : ∀ p ∈ W, HasFDerivAt ψ (fderiv ℝ ψ p) p := fun p hp =>
    ((hψa p hp).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e₀, he₀⟩ := hinvt x hxW
  let O := (hψa x hxW).toOpenPartialHomeomorph ψ (he₀ ▸ hψd x hxW) (by simp)
  have hO : (O : (Fin n → ℝ) → (Fin n → ℝ)) = ψ := rfl
  set φ : (Fin n → ℝ) → (Fin n → ℝ) := ⇑O.symm with hφdef
  have hxs : x ∈ O.source := (hψa x hxW).mem_toOpenPartialHomeomorph_source _ _
  -- the region of the inverse
  set T := O.target ∩ φ ⁻¹' W with hTdef
  have hTo : IsOpen T := O.continuousOn_symm.isOpen_inter_preimage O.open_target hWo
  have hpt : ∀ q ∈ T, φ q ∈ W ∧ φ q ∈ O.source ∧ ψ (φ q) = q := fun q hq =>
    ⟨hq.2, O.map_target hq.1, O.right_inv hq.1⟩
  have hxT : ψ x ∈ T := ⟨O.map_source hxs, by show φ (O x) ∈ W; rw [hφdef, O.left_inv hxs]; exact hxW⟩
  have hφd : ∀ q ∈ T, ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ ψ (φ q) ∧
      HasFDerivAt φ (e.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) q := fun q hq => by
    obtain ⟨e, he⟩ := hinvt (φ q) (hpt q hq).1
    exact ⟨e, he, O.hasFDerivAt_symm hq.1 (he ▸ hψd (φ q) (hpt q hq).1)⟩
  have hφs : ∀ q ∈ T, ContDiffAt ℝ inf φ q := fun q hq => by
    obtain ⟨e, he⟩ := hinvt (φ q) (hpt q hq).1
    exact O.contDiffAt_symm hq.1 (he ▸ hψd (φ q) (hpt q hq).1) (hψa (φ q) (hpt q hq).1)
  have hinv1 : ∀ q ∈ T, ∀ w, fderiv ℝ ψ (φ q) (fderiv ℝ φ q w) = w := fun q hq w => by
    obtain ⟨e, he, hd⟩ := hφd q hq
    rw [hd.fderiv, ← he]; simp
  have hinv2 : ∀ q ∈ T, ∀ w, fderiv ℝ φ q (fderiv ℝ ψ (φ q) w) = w := fun q hq w => by
    obtain ⟨e, he, hd⟩ := hφd q hq
    rw [hd.fderiv, ← he]; simp
  have hD2 : ∀ q ∈ T, ContDiffAt ℝ inf (fderiv ℝ φ) q := fun q hq => (hφs q hq).fderiv_right (by simp)
  -- the form in the Frobenius coordinates
  set Lt : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun q u v => G (φ q) (fderiv ℝ φ q u) (fderiv ℝ φ q v) with hLt
  have hLs : ∀ q ∈ T, ∀ u v, ContDiffAt ℝ inf (fun q => Lt q u v) q := fun q hq u v => by
    have h1 : ContDiffAt ℝ inf (fun q => G (φ q)) q :=
      (hG.contDiffAt (hU.mem_nhds (hWU (hpt q hq).1))).comp q (hφs q hq)
    exact (h1.clm_apply ((hD2 q hq).clm_apply contDiffAt_const)).clm_apply ((hD2 q hq).clm_apply contDiffAt_const)
  have hradL : ∀ q ∈ T, ∀ a, (∀ w, Lt q a w = 0) ↔ a ∈ leafDir hk := fun q hq a => by
    rw [← hmap' (φ q) (hpt q hq).1, Submodule.mem_map]
    constructor
    · intro h
      refine ⟨fderiv ℝ φ q a, mem_rad.2 fun w => ?_, hinv1 q hq a⟩
      have := h (fderiv ℝ ψ (φ q) w)
      rwa [show Lt q a (fderiv ℝ ψ (φ q) w) = G (φ q) (fderiv ℝ φ q a) w by simp only [hLt, hinv2 q hq]] at this
    · rintro ⟨v, hv, rfl⟩ w
      simp only [hLt, ContinuousLinearMap.coe_coe, hinv2 q hq]
      exact mem_rad.1 hv _
  have hLsym : ∀ q ∈ T, ∀ a b, Lt q a b = Lt q b a := fun q hq a b => hsym _ (hWU (hpt q hq).1) _ _
  -- invariance along the leaves
  set V₀ := O.source ∩ W with hV₀
  have hV₀o : IsOpen V₀ := O.open_source.inter hWo
  have hV₀T : ∀ p ∈ V₀, ψ p ∈ T ∧ φ (ψ p) = p := fun p hp => by
    have h1 : φ (ψ p) = p := O.left_inv hp.1
    exact ⟨⟨O.map_source hp.1, by show φ (ψ p) ∈ W; rw [h1]; exact hp.2⟩, h1⟩
  have hleaf : ∀ q ∈ T, ∀ a ∈ leafDir hk, ∀ u v, fderiv ℝ (fun q => Lt q u v) q a = 0 := by
    intro q hq a ha u v
    obtain ⟨hpW, hps, hψφ⟩ := hpt q hq
    set p := φ q
    have hpV : p ∈ V₀ := ⟨hps, hpW⟩
    let fld : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) := fun w p => if p ∈ V₀ then fderiv ℝ φ (ψ p) w else 0
    have hfe : ∀ w, fld w =ᶠ[𝓝 p] fun p => fderiv ℝ φ (ψ p) w := fun w =>
      Filter.eventually_of_mem (hV₀o.mem_nhds hpV) fun p' hp' => if_pos hp'
    have hc : ∀ w, ContDiffAt ℝ inf (fun p => fderiv ℝ φ (ψ p) w) p := fun w => by
      have hg : ContDiffAt ℝ inf (fderiv ℝ φ) (ψ p) := by rw [hψφ]; exact hD2 q hq
      exact (hg.comp p (hψa p hpW)).clm_apply contDiffAt_const
    -- the derivative of `p ↦ Dφ(ψ p) w`
    have hdc : ∀ w, HasFDerivAt (fun p => fderiv ℝ φ (ψ p) w) ((((fderiv ℝ (fderiv ℝ φ) q).comp (fderiv ℝ ψ p)).flip) w) p := fun w => by
      have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) q) (ψ p) := by
        rw [hψφ]; exact ((hD2 q hq).differentiableAt (by simp)).hasFDerivAt
      have h2 := (h1.comp p (hψd p hpW)).clm_apply (hasFDerivAt_const w p)
      refine h2.congr_fderiv ?_
      ext z; simp
    have hbr : ∀ w, vbracket (fld a) (fld w) p = 0 := fun w => by
      unfold vbracket
      rw [(hfe w).fderiv_eq, (hfe a).fderiv_eq, (hdc w).fderiv, (hdc a).fderiv, (hfe a).eq_of_nhds, (hfe w).eq_of_nhds]
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_comp', Function.comp_apply]
      rw [hψφ, hinv1 q hq, hinv1 q hq, (hφs q hq).isSymmSndFDerivAt (by simp) a w, sub_self]
    have hker : ∀ᶠ p' in 𝓝 p, fld a p' ∈ rad (G p') :=
      Filter.eventually_of_mem (hV₀o.mem_nhds hpV) fun p' hp' => by
        obtain ⟨hT', h1⟩ := hV₀T p' hp'
        rw [show fld a p' = fderiv ℝ φ (ψ p') a from if_pos hp']
        rw [← hmap' p' hp'.2] at ha
        obtain ⟨v', hv', rfl⟩ := ha
        have h2 := hinv2 (ψ p') hT' v'
        rw [h1] at h2
        rw [ContinuousLinearMap.coe_coe, h2]; exact hv'
    have hL := hinv (fld a) (fld u) (fld v) p (hWU hpW) ((hc a).congr_of_eventuallyEq (hfe a)) ((hc u).congr_of_eventuallyEq (hfe u))
      ((hc v).congr_of_eventuallyEq (hfe v)) hker
    have hev : (fun p' => G p' (fld u p') (fld v p')) =ᶠ[𝓝 p] fun p' => Lt (ψ p') u v :=
      Filter.eventually_of_mem (hV₀o.mem_nhds hpV) fun p' hp' => by
        simp only [hLt, (hV₀T p' hp').2]
        rw [show fld u p' = fderiv ℝ φ (ψ p') u from if_pos hp', show fld v p' = fderiv ℝ φ (ψ p') v from if_pos hp']
    unfold lieG at hL
    rw [hbr u, hbr v, map_zero, ContinuousLinearMap.zero_apply, (G p (fld u p)).map_zero, sub_zero, sub_zero, hev.fderiv_eq] at hL
    have hdL : DifferentiableAt ℝ (fun q => Lt q u v) (ψ p) := by rw [hψφ]; exact (hLs q hq u v).differentiableAt (by simp)
    rw [show (fun p' => Lt (ψ p') u v) = (fun q => Lt q u v) ∘ ψ from rfl, fderiv_comp p (f := ψ) (g := fun q => Lt q u v) hdL ((hψd p hpW).differentiableAt)] at hL
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at hL
    rw [(hfe a).eq_of_nhds, hψφ, hinv1 q hq] at hL
    exact hL
  -- the ball of the leaf space
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hTo (ψ x) hxT
  set B := Metric.ball (ψ x) ε
  set c := ψ x - tr k (ψ x)
  have htc : tr k c = 0 := by rw [map_sub, tr_tr, sub_self]
  have hσB : ∀ q ∈ B, c + tr k q ∈ B := fun q hq => by
    rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
    have e : c + tr k q - ψ x = tr k (q - ψ x) := by simp only [c, map_sub]; abel
    rw [e]; exact lt_of_le_of_lt (tr_norm _) hq
  have hconst : ∀ q ∈ B, ∀ u v, Lt q u v = Lt (c + tr k q) u v := fun q hq u v => by
    set l := AffineMap.lineMap (k := ℝ) (c + tr k q) q
    have hlc : Continuous l := AffineMap.lineMap_continuous
    set S := l ⁻¹' B
    have hSo : IsOpen S := Metric.isOpen_ball.preimage hlc
    have hSc : Convex ℝ S := (convex_ball _ _).affine_preimage l
    have h0 : (0 : ℝ) ∈ S := by show l 0 ∈ B; simp [l, hσB q hq]
    have h1 : (1 : ℝ) ∈ S := by show l 1 ∈ B; simpa [l] using hq
    have hdir : q - (c + tr k q) ∈ leafDir hk := by
      rw [mem_leafDir, map_sub, map_add, htc, tr_tr]; simp
    have hd : ∀ t ∈ S, HasDerivAt (fun t => Lt (l t) u v) 0 t := fun t ht => by
      have hlt : l t ∈ T := hball ht
      have h2 := ((hLs (l t) hlt u v).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a := c + tr k q) (b := q) (x := t))
      rwa [hleaf (l t) hlt _ hdir] at h2
    have := hSo.is_const_of_deriv_eq_zero hSc.isPreconnected (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) h1 h0
    simpa [l] using this
  -- the coordinates, the region and the descended form
  set V := (O.source ∩ ψ ⁻¹' B) ∩ W
  have hVo : IsOpen V := (O.continuousOn.isOpen_inter_preimage O.open_source Metric.isOpen_ball).inter hWo
  have hVB : ∀ p ∈ V, ψ p ∈ B ∧ φ (ψ p) = p ∧ ψ p ∈ T := fun p hp => ⟨hp.1.2, O.left_inv hp.1.1, hball hp.1.2⟩
  refine ⟨V, ψ, fun y b b' => Lt (c + tr k y) b b', hVo, ⟨⟨hxs, Metric.mem_ball_self hε⟩, hxW⟩, fun p hp => hWU hp.2,
    hψ.mono fun p hp => hp.2, O.injOn.mono fun p hp => hp.1.1, fun p hp => hinvt p hp.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v
    obtain ⟨-, h1, hT'⟩ := hVB p hp
    rw [← mem_leafDir hk, ← hmap' p hp.2, Submodule.mem_map]
    refine ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨v', hv', he⟩ => ?_⟩
    have h2 := congrArg (fderiv ℝ φ (ψ p)) he
    have h3 := hinv2 (ψ p) hT'
    rw [h1] at h3
    simp only [ContinuousLinearMap.coe_coe, h3] at h2
    rwa [← h2]
  · intro p hp u v
    obtain ⟨hB, h1, hT'⟩ := hVB p hp
    have hbil : ∀ a b, Lt (ψ p) a b = Lt (ψ p) (tr k a) (tr k b) := fun a b => by
      have hl : ∀ a b, Lt (ψ p) a b = Lt (ψ p) (tr k a) b := fun a b => by
        have e : a = tr k a + (a - tr k a) := by abel
        conv_lhs => rw [e]
        have hz := (hradL (ψ p) hT' _).2 (sub_tr_mem hk a) b
        simp only [hLt] at hz
        simp only [hLt, map_add, ContinuousLinearMap.add_apply, hz, add_zero]
      rw [hl, hLsym _ hT', hl, hLsym _ hT']
    have e : G p u v = Lt (ψ p) (fderiv ℝ ψ p u) (fderiv ℝ ψ p v) := by
      have h3 := hinv2 (ψ p) hT'
      rw [h1] at h3
      simp only [hLt, h1, h3]
    show _ = Lt (c + tr k (tr k (ψ p))) _ _
    rw [e, hbil, tr_tr, ← hconst _ hB]
  · intro p hp b hb hall
    obtain ⟨hB, -, -⟩ := hVB p hp
    have hσ := hball (hσB _ hB)
    have hz : ∀ w, Lt (c + tr k (ψ p)) b w = 0 := fun w => by
      have e : Lt (c + tr k (ψ p)) b w = Lt (c + tr k (ψ p)) b (tr k w) := by
        rw [hLsym _ hσ, hLsym _ hσ b]
        have e2 : w = tr k w + (w - tr k w) := by abel
        conv_lhs => rw [e2]
        have hz := (hradL _ hσ _).2 (sub_tr_mem hk w) b
        simp only [hLt] at hz
        simp only [hLt, map_add, ContinuousLinearMap.add_apply, hz, add_zero]
      rw [e]
      have := hall (tr k w) (tr_tr w)
      simpa [tr_tr] using this
    have := (mem_leafDir hk b).1 ((hradL _ hσ b).1 hz)
    rwa [hb] at this
  · rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩ b b'
    show Lt (c + tr k (tr k (ψ p))) b b' = Lt (c + tr k (tr k (ψ p))) b' b
    rw [tr_tr]
    exact hLsym _ (hball (hσB _ (hVB p hp).1)) b b'
  · intro b b'
    rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hσ := hball (hσB _ (hVB p hp).1)
    have h2 : ContDiffAt ℝ inf (fun y : Fin n → ℝ => c + tr k y) (ψ p) := contDiffAt_const.add (tr k).contDiff.contDiffAt
    have h3 := (hLs _ (by rw [tr_tr]; exact hσ) b b').comp (tr k (ψ p)) (contDiffAt_const.add (tr k).contDiff.contDiffAt)
    exact h3.contDiffWithinAt

end QEG.PaperI.LeafSpace
