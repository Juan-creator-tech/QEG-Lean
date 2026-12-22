module

public import QEG.PaperI.Locality
public import QEG.PaperI.HistoryReturn

/-!
# Paper I, Prop. «Formal content of the reflexive clause»: the history clause, derived

* `HistoryReturn.ofHistories`: the return along a segment is the transport of the datum along the
  history, `R_{[a,b]} w = q_{a,w}(b)`; the composite law and `R_{[a,a]} = I` are derived from the
  junction clause (at a junction the datum is the recorded datum of the same bearer, so the
  history continued from it is the same history), and the return is invertible;
* `additive_monotone_linear`, `coordinate_affine_unique`: the additive coordinate of the history is
  unique up to `t ↦ λt + c`, `λ > 0`.
-/

@[expose] public section

namespace QEG.PaperI

/-- **The return from the histories.** `hist a w` is the history of the retained datum that has the
datum `w` at the point `a`. The junction clause: the history continued from its datum at `b` is
the same history. Then `R_{[a,b]} w := hist a w b` satisfies the composite law, is the identity on
a degenerate segment and is invertible. -/
def HistoryReturn.ofHistories {W : Type*} [TopologicalSpace W] (hist : ℝ → W → ℝ → W)
    (hstart : ∀ a w, hist a w a = w) (hjunction : ∀ a b w, hist b (hist a w b) = hist a w)
    (hcont : ∀ w, Continuous fun p : ℝ × ℝ => hist p.1 w p.2) :
    HistoryReturn W where
  Ret a b :=
    { toFun := fun w => hist a w b
      invFun := fun w => hist b w a
      left_inv := fun w => by
        show hist b (hist a w b) a = w
        rw [hjunction, hstart]
      right_inv := fun w => by
        show hist a (hist b w a) b = w
        rw [hjunction, hstart] }
  comp a b c := by
    ext w
    show hist a w c = hist b (hist a w b) c
    rw [hjunction]
  cont w := hcont w

/-- A monotone additive map of the line is linear. -/
theorem additive_monotone_linear (A : ℝ → ℝ) (hadd : ∀ x y, A (x + y) = A x + A y)
    (hmono : Monotone A) (x : ℝ) : A x = A 1 * x := by
  have h0 : A 0 = 0 := by have := hadd 0 0; simp at this; linarith
  let Ah : ℝ →+ ℝ :=
    { toFun := A
      map_zero' := h0
      map_add' := hadd }
  have hq : ∀ q : ℚ, A q = A 1 * q := fun q => by
    have := map_ratCast_smul Ah ℝ ℝ q 1
    simpa [Ah, mul_comm] using this
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · -- `A x < A 1 x`: a rational `q < x` with `A x < A 1 q` contradicts monotonicity
    have h1 : 0 ≤ A 1 := by have := hmono (show (0 : ℝ) ≤ 1 by norm_num); linarith [h0]
    rcases h1.lt_or_eq with h1 | h1
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show A x / A 1 < x by
        rw [div_lt_iff₀ h1]; linarith)
      have := hmono hq2.le
      rw [hq] at this
      rw [div_lt_iff₀ h1] at hq1
      linarith
    · rw [← h1] at h
      have : A x ≥ 0 := by
        obtain ⟨q, -, hq2⟩ := exists_rat_btwn (show x - 1 < x by linarith)
        have := hmono hq2.le; rw [hq, ← h1, zero_mul] at this; linarith
      linarith
  · have h1 : 0 ≤ A 1 := by have := hmono (show (0 : ℝ) ≤ 1 by norm_num); linarith [h0]
    rcases h1.lt_or_eq with h1 | h1
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < A x / A 1 by
        rw [lt_div_iff₀ h1]; linarith)
      have := hmono hq1.le
      rw [hq] at this
      rw [lt_div_iff₀ h1] at hq2
      linarith
    · rw [← h1] at h
      have : A x ≤ 0 := by
        obtain ⟨q, hq1, -⟩ := exists_rat_btwn (show x < x + 1 by linarith)
        have := hmono hq1.le; rw [hq, ← h1, zero_mul] at this; linarith
      linarith

/-- **The additive coordinate is unique up to `λt + c`.** If two coordinates `φ, ψ` both turn the
transitive group of the history into translations, the change of coordinate `f = ψ ∘ φ⁻¹` satisfies
`f(x + c) = f(x) + A(c)` with `A` additive and monotone, hence `f(x) = λx + f(0)`. -/
theorem coordinate_affine_unique (f : ℝ → ℝ) (hf : Monotone f) (A : ℝ → ℝ)
    (htrans : ∀ x c, f (x + c) = f x + A c) : ∀ x, f x = A 1 * x + f 0 := by
  have hadd : ∀ c d, A (c + d) = A c + A d := fun c d => by
    have h1 := htrans 0 (c + d)
    have h2 := htrans c d
    have h3 := htrans 0 c
    rw [zero_add] at h1 h3
    linarith
  have hA : ∀ c, A c = f c - f 0 := fun c => by have := htrans 0 c; rw [zero_add] at this; linarith
  have hmono : Monotone A := fun c d hcd => by rw [hA, hA]; linarith [hf hcd]
  intro x
  rw [← additive_monotone_linear A hadd hmono x, hA]; ring

end QEG.PaperI

/-! ## Lemma «The physical quotient is a manifold»: involutivity, Frobenius -/

namespace QEG.PaperI

section Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lie bracket of vector fields on an open part of a vector space. -/
noncomputable def vbracket (X Y : E → E) (p : E) : E := fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

/-- The Lie derivative of a field of bilinear forms, evaluated on vector fields:
`(ℒ_X G)(Y,Z) = X·G(Y,Z) − G([X,Y],Z) − G(Y,[X,Z])`. -/
noncomputable def lieG (G : E → E →L[ℝ] E →L[ℝ] ℝ) (X Y Z : E → E) (p : E) : ℝ :=
  fderiv ℝ (fun q => G q (Y q) (Z q)) p (X p) - G p (vbracket X Y p) (Z p) -
    G p (Y p) (vbracket X Z p)

/-- **The radical is involutive.** If `Y` is a section of the radical (`G(Y,·) = 0`) and
`ℒ_X G = 0`, then `G([X,Y], Z) = 0` for every `Z`: `[X,Y]` lies in the radical. -/
theorem radical_involutive (G : E → E →L[ℝ] E →L[ℝ] ℝ) (X Y Z : E → E)
    (hY : ∀ p v, G p (Y p) v = 0) (hL : ∀ p, lieG G X Y Z p = 0) (p : E) :
    G p (vbracket X Y p) (Z p) = 0 := by
  have h0 : (fun q => G q (Y q) (Z q)) = fun _ => 0 := funext fun q => hY q _
  have := hL p
  simp only [lieG, h0, hY p, sub_zero] at this
  rw [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_sub, neg_eq_zero] at this
  exact this

/-- **The Frobenius theorem** (cited), for the kernel distribution of a smooth field of bilinear
forms: the kernel of a `C^∞` field `G` of constant rank `k` on an open set of `ℝⁿ` is a smooth
distribution; if it is involutive it is integrable — near every point there are smooth coordinates
in which it is spanned by the first `k` coordinate directions. -/
def Cited.Frobenius : Prop :=
  ∀ (n k : ℕ) (hk : k ≤ n) (U : Set (Fin n → ℝ))
    (G : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ),
    IsOpen U → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U →
    (∀ p ∈ U, Module.finrank ℝ (LinearMap.ker ((G p : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) = k) →
    (∀ X Y : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y →
      (∀ p ∈ U, X p ∈ LinearMap.ker ((G p : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) → (∀ p ∈ U, Y p ∈ LinearMap.ker ((G p : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) → ∀ p ∈ U, vbracket X Y p ∈ LinearMap.ker ((G p : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) →
    ∀ x ∈ U, ∃ (W : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin n → ℝ)), IsOpen W ∧ x ∈ W ∧
      W ⊆ U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ W ∧ (∀ p ∈ W, (fderiv ℝ ψ p).IsInvertible) ∧
      ∀ p ∈ W, (LinearMap.ker ((G p : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))).map (fderiv ℝ ψ p : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        Submodule.span ℝ (Set.range fun i : Fin k => Pi.single (Fin.castLE hk i) (1 : ℝ))

/-- **Lemma «The physical quotient is a manifold».** If the radical of `G` has constant rank and `G`
is invariant along it (`ℒ_X G = 0` for the smooth local sections `X` of the radical), the radical is involutive
(`radical_involutive`) and therefore integrable (Frobenius): near every point there are coordinates
in which the radical is spanned by the first coordinate directions. -/
theorem radical_integrable (hF : Cited.Frobenius) {n k : ℕ} (hk : k ≤ n) (U : Set (Fin n → ℝ))
    (hU : IsOpen U) (G : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U)
    (hrank : ∀ p ∈ U, Module.finrank ℝ (LinearMap.ker ((G p : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) = k)
    (hinv : ∀ (X Y Z : (Fin n → ℝ) → (Fin n → ℝ)) (p : Fin n → ℝ), p ∈ U → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X p →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y p → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z p →
      (∀ᶠ q in nhds p, X q ∈ LinearMap.ker ((G q : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) → lieG G X Y Z p = 0) :
    ∀ x ∈ U, ∃ (W : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin n → ℝ)), IsOpen W ∧ x ∈ W ∧
      W ⊆ U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ W ∧ (∀ p ∈ W, (fderiv ℝ ψ p).IsInvertible) ∧
      ∀ p ∈ W, (LinearMap.ker ((G p : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))).map
        (fderiv ℝ ψ p : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        Submodule.span ℝ (Set.range fun i : Fin k => Pi.single (Fin.castLE hk i) (1 : ℝ)) := by
  refine hF n k hk U G hU hG hrank ?_
  intro X Y hXs hYs hX hY p hp
  rw [LinearMap.mem_ker]
  ext v
  have hL := hinv X Y (fun _ => v) p hp hXs.contDiffAt hYs.contDiffAt contDiffAt_const (Filter.eventually_of_mem (hU.mem_nhds hp) hX)
  have hYp : (G p) (Y p) = 0 := LinearMap.mem_ker.mp (hY p hp)
  have hev : (fun q => G q (Y q) v) =ᶠ[nhds p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [show (G q) (Y q) = 0 from LinearMap.mem_ker.mp (hY q hq)]; rfl
  simp only [lieG, hev.fderiv_eq, hYp, ContinuousLinearMap.zero_apply, sub_zero] at hL
  rw [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_sub, neg_eq_zero] at hL
  simpa using hL

end Radical

end QEG.PaperI
