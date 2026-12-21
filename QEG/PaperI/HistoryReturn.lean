module

public import QEG.PaperI.Principle

/-!
# Paper I, Proposition «Formal content of the reflexive clause»: the history return

Along an oriented primitive history the returned datum evolves by internal automorphisms of the
retained block `W`. Write `Ret a b` for the return along the segment from `a` to `b` of the
history line `P = ℝ`. The derivation of the paper gives:

* the composite law `Ret a c = Ret b c * Ret a b` (the datum at a junction is the recorded datum
  of the same bearer), hence `Ret a a = 1` and `Ret b a = (Ret a b)⁻¹`;
* strong continuity: `(a, b) ↦ Ret a b w` is continuous for every `w`;
* a group `T` of orientation-preserving automorphisms of the line (order automorphisms of `ℝ`,
  which are homeomorphisms) acting transitively, by the absence of a clock, and preserving the
  returns, by the selector clause.

Proved here:

* `trivial_or_free`: **trivial versus nontrivial return.** Either the return is trivial on every
  segment, or `T` acts freely. This is the argument of the paper: a nontrivial element of `T`
  with a fixed point produces, near a fixed point, a nondegenerate segment on which the return is
  trivial; transitivity transports it to every point, and a supremum argument with the composite
  law and strong continuity makes the return trivial on every segment.
* `one_parameter_group`: with Hölder's theorem (cited: a group acting freely and transitively on
  the line by orientation-preserving homeomorphisms is conjugate to the translations), there is an
  additive coordinate `t` in which `Ret a b = R (t b - t a)` with `R (t + s) = R t * R s`,
  `R 0 = 1`, `R (-t) = (R t)⁻¹` (reversal), and `t ↦ R t w` continuous: equation
  `qeghistoryreflexiveidentity`.
* `return_preserves_recorded`: a return that is an automorphism of the complete data preserves a
  recorded Hessian.
-/

@[expose] public section

namespace QEG.PaperI

open Set Filter Topology

/-- **Hölder's theorem** (Hölder 1901; Farb–Franks 2003), in the form used by the paper: a group of
orientation-preserving homeomorphisms of the line acting freely and transitively is conjugate to
the group of translations. Cited. -/
def Cited.HoelderLine : Prop :=
  ∀ T : Subgroup (ℝ ≃o ℝ), (∀ σ ∈ T, ∀ a, σ a = a → σ = 1) → (∀ a b, ∃ σ ∈ T, σ a = b) →
    ∃ φ : ℝ ≃o ℝ, ∀ σ ∈ T, ∃ c : ℝ, ∀ x, φ (σ x) = φ x + c

/-- A history return on the line `ℝ`, with values in the permutations of the retained block. -/
structure HistoryReturn (W : Type*) [TopologicalSpace W] where
  /-- The return along the segment from `a` to `b`. -/
  Ret : ℝ → ℝ → Equiv.Perm W
  /-- The composite law. -/
  comp : ∀ a b c, Ret a c = Ret b c * Ret a b
  /-- Strong continuity. -/
  cont : ∀ w, Continuous fun p : ℝ × ℝ => Ret p.1 p.2 w

namespace HistoryReturn

variable {W : Type*} [TopologicalSpace W] [T2Space W] (H : HistoryReturn W)

theorem ret_self (a : ℝ) : H.Ret a a = 1 := by
  have h := H.comp a a a
  have : H.Ret a a * H.Ret a a = H.Ret a a * 1 := by rw [← h, mul_one]
  exact mul_left_cancel this

theorem ret_symm (a b : ℝ) : H.Ret b a = (H.Ret a b)⁻¹ := by
  have h := H.comp a b a
  rw [H.ret_self] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem cont_snd (a : ℝ) (w : W) : Continuous fun b => H.Ret a b w :=
  (H.cont w).comp (Continuous.prodMk continuous_const continuous_id)

theorem cont_fst (b : ℝ) (w : W) : Continuous fun a => H.Ret a b w :=
  (H.cont w).comp (Continuous.prodMk continuous_id continuous_const)

/-- The set of right endpoints `z` with `Ret a z = 1` is closed. -/
theorem isClosed_trivial_snd (a : ℝ) : IsClosed {z | H.Ret a z = 1} := by
  have : {z | H.Ret a z = 1} = ⋂ w, {z | H.Ret a z w = w} := by
    ext z; simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h w; rw [h]; rfl
    · intro h; ext w; simpa using h w
  rw [this]
  exact isClosed_iInter fun w => isClosed_eq (H.cont_snd a w) continuous_const

theorem isClosed_trivial_fst (b : ℝ) : IsClosed {z | H.Ret z b = 1} := by
  have : {z | H.Ret z b = 1} = ⋂ w, {z | H.Ret z b w = w} := by
    ext z; simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h w; rw [h]; rfl
    · intro h; ext w; simpa using h w
  rw [this]
  exact isClosed_iInter fun w => isClosed_eq (H.cont_fst b w) continuous_const

/-- **Propagation to the right.** If at every point the return is trivial on a nondegenerate
segment starting there, it is trivial on every segment `[p, y]`. -/
theorem propagate_right (hloc : ∀ p, ∃ δ > 0, ∀ x ∈ Ioo p (p + δ), H.Ret p x = 1) (p y : ℝ)
    (hpy : p ≤ y) : H.Ret p y = 1 := by
  by_contra hne
  -- the first point after `p` where the return stops being trivial
  set S := {z | p ≤ z ∧ ∀ x ∈ Icc p z, H.Ret p x = 1} with hS
  have hpS : p ∈ S := ⟨le_rfl, fun x hx => by rw [le_antisymm hx.2 hx.1, H.ret_self]⟩
  have hbdd : BddAbove S := ⟨y, fun z hz => by
    by_contra hzy; push Not at hzy; exact hne (hz.2 y ⟨hpy, hzy.le⟩)⟩
  set s := sSup S
  have hps : p ≤ s := le_csSup hbdd hpS
  have hIco : ∀ x ∈ Ico p s, H.Ret p x = 1 := fun x hx => by
    obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup ⟨p, hpS⟩ hx.2
    exact hz.2 x ⟨hx.1, hxz.le⟩
  have hs1 : H.Ret p s = 1 := by
    rcases eq_or_lt_of_le hps with h | h
    · rw [← h, H.ret_self]
    · have hcl := H.isClosed_trivial_snd p
      have hsub : Ico p s ⊆ {z | H.Ret p z = 1} := fun x hx => hIco x hx
      have := (hcl.closure_subset_iff.mpr hsub)
      rw [closure_Ico h.ne] at this
      exact this ⟨hps, le_rfl⟩
  obtain ⟨δ, hδ, hloc'⟩ := hloc s
  have hmem : s + δ / 2 ∈ S := by
    refine ⟨by linarith, fun x hx => ?_⟩
    rcases lt_or_ge x s with h | h
    · exact hIco x ⟨hx.1, h⟩
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [← h', hs1]
      · rw [H.comp p s x, hloc' x ⟨h', by linarith [hx.2]⟩, hs1, one_mul]
  have := le_csSup hbdd hmem
  linarith

/-- **Trivial on every segment.** Local triviality to the right at every point makes the return
trivial. -/
theorem trivial_of_local_right (hloc : ∀ p, ∃ δ > 0, ∀ x ∈ Ioo p (p + δ), H.Ret p x = 1)
    (a b : ℝ) : H.Ret a b = 1 := by
  rcases le_total a b with h | h
  · exact H.propagate_right hloc a b h
  · rw [H.ret_symm, H.propagate_right hloc b a h, inv_one]

/-- Local triviality to the left at every point makes the return trivial. -/
theorem trivial_of_local_left (hloc : ∀ p, ∃ δ > 0, ∀ x ∈ Ioo (p - δ) p, H.Ret x p = 1)
    (a b : ℝ) : H.Ret a b = 1 := by
  -- the reversed return `Ret' a b = Ret (-a) (-b)` is trivial to the right
  let H' : HistoryReturn W :=
    { Ret := fun a b => H.Ret (-a) (-b)
      comp := fun a b c => H.comp _ _ _
      cont := fun w => (H.cont w).comp (Continuous.prodMk continuous_fst.neg continuous_snd.neg) }
  have hloc' : ∀ p, ∃ δ > 0, ∀ x ∈ Ioo p (p + δ), H'.Ret p x = 1 := fun p => by
    obtain ⟨δ, hδ, h⟩ := hloc (-p)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    show H.Ret (-p) (-x) = 1
    rw [H.ret_symm, h (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, inv_one]
  have := H'.trivial_of_local_right hloc' (-a) (-b)
  simpa [H'] using this

variable (T : Subgroup (ℝ ≃o ℝ))

/-- **The key step.** If a nontrivial element of `T` has a fixed point, the return is trivial on
a nondegenerate segment at some point, to the right or to the left. -/
theorem local_trivial_of_fixed (hinv : ∀ σ ∈ T, ∀ a b, H.Ret (σ a) (σ b) = H.Ret a b)
    {σ : ℝ ≃o ℝ} (hσ : σ ∈ T) (hσ1 : σ ≠ 1) {a : ℝ} (ha : σ a = a) :
    ∃ e, ∃ δ > 0, (∀ x ∈ Ioo e (e + δ), H.Ret e x = 1) ∨ (∀ x ∈ Ioo (e - δ) e, H.Ret x e = 1) := by
  obtain ⟨b, hb⟩ : ∃ b, σ b ≠ b := by
    by_contra h; push Not at h; exact hσ1 (OrderIso.ext (funext h))
  have hcont : ∀ τ : ℝ ≃o ℝ, Continuous τ := fun τ => τ.continuous
  have hFix : ∀ τ : ℝ ≃o ℝ, IsClosed {x | τ x = x} := fun τ =>
    isClosed_eq (hcont τ) continuous_id
  -- an element moving every point of an open interval up, with a fixed endpoint
  -- generic step: on an interval `I` without fixed points of `τ` and `τ x > x` there,
  -- `Ret x (τ x) = 1` whenever `τ` fixes a point `e` with `Ret e (τ x) = Ret e x`
  have step : ∀ τ ∈ T, ∀ e, τ e = e → ∀ x, H.Ret x (τ x) = 1 := fun τ hτ e he x => by
    have h1 : H.Ret e (τ x) = H.Ret e x := by rw [← hinv τ hτ e x, he]
    rw [H.comp e x (τ x)] at h1
    exact mul_right_cancel (h1.trans (one_mul _).symm)
  -- telescoping: `Ret x (τ^n x) = 1`
  have tele : ∀ τ ∈ T, ∀ e, τ e = e → ∀ x (n : ℕ), H.Ret x ((τ ^ n) x) = 1 := by
    intro τ hτ e he x n
    induction n with
    | zero => simp [H.ret_self]
    | succ n ih =>
      rw [H.comp x ((τ ^ n) x) ((τ ^ (n + 1)) x), ih, mul_one, pow_succ']
      exact step τ hτ e he _
  rcases lt_or_gt_of_ne (show b ≠ a by rintro rfl; exact hb ha) with hba | hab
  · -- `b < a`: the first fixed point above `b`
    set F := {x | σ x = x} ∩ Ici b
    have hFne : F.Nonempty := ⟨a, ha, hba.le⟩
    have hFbdd : BddBelow F := ⟨b, fun x hx => hx.2⟩
    set v := sInf F
    have hvF : v ∈ F := (hFix σ).inter isClosed_Ici |>.csInf_mem hFne hFbdd
    have hbv : b < v := lt_of_le_of_ne hvF.2 (fun h => hb (h ▸ hvF.1))
    have hnofix : ∀ x ∈ Ico b v, σ x ≠ x := fun x hx hx' =>
      absurd (csInf_le hFbdd ⟨hx', hx.1⟩) (not_le.mpr hx.2)
    -- the sign of `σ x - x` is constant on `[b, v)`
    obtain ⟨τ, hτ, hτv, hup⟩ : ∃ τ ∈ T, τ v = v ∧ ∀ x ∈ Ico b v, x < τ x ∧ τ x < v := by
      have hsign : (∀ x ∈ Ico b v, x < σ x) ∨ (∀ x ∈ Ico b v, σ x < x) := by
        by_contra hc
        push Not at hc
        obtain ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hc
        have hx1' : σ x < x := lt_of_le_of_ne hx1 (hnofix x hx)
        have hy1' : y < σ y := lt_of_le_of_ne hy1 (fun h => hnofix y hy h.symm)
        -- intermediate value theorem on `σ z - z` between `x` and `y`
        have hc : ContinuousOn (fun z => σ z - z) (uIcc x y) :=
          ((hcont σ).sub continuous_id).continuousOn
        have h0 : (0 : ℝ) ∈ uIcc (σ x - x) (σ y - y) := by
          rw [mem_uIcc]; left; constructor <;> linarith
        obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc h0
        have hzI : z ∈ Ico b v := by
          rcases le_total x y with hxy | hxy
          · rw [uIcc_of_le hxy] at hz; exact ⟨hx.1.trans hz.1, lt_of_le_of_lt hz.2 hy.2⟩
          · rw [uIcc_of_ge hxy] at hz; exact ⟨hy.1.trans hz.1, lt_of_le_of_lt hz.2 hx.2⟩
        exact hnofix z hzI (by simp only at hz0; linarith)
      rcases hsign with h | h
      · refine ⟨σ, hσ, hvF.1, fun x hx => ⟨h x hx, ?_⟩⟩
        have := σ.strictMono hx.2; rwa [hvF.1] at this
      · refine ⟨σ⁻¹, T.inv_mem hσ, ?_, fun x hx => ⟨?_, ?_⟩⟩
        · show σ.symm v = v
          rw [OrderIso.symm_apply_eq]; exact hvF.1.symm
        · show x < σ.symm x
          have := h x hx
          rw [← σ.lt_iff_lt, OrderIso.apply_symm_apply]; exact this
        · show σ.symm x < v
          rw [OrderIso.symm_apply_lt, hvF.1]; exact hx.2
    -- the orbit `τ^n x` increases to `v`
    refine ⟨v, v - b, by linarith, Or.inr fun x hx => ?_⟩
    have hxI : x ∈ Ico b v := ⟨by linarith [hx.1], hx.2⟩
    set u : ℕ → ℝ := fun n => (τ ^ n) x
    have hu_succ : ∀ n, u (n + 1) = τ (u n) := fun n => by simp [u, pow_succ']
    have huI : ∀ n, u n ∈ Ico b v := by
      intro n
      induction n with
      | zero => simpa [u] using hxI
      | succ n ih =>
        rw [hu_succ]
        exact ⟨ih.1.trans (hup _ ih).1.le, (hup _ ih).2⟩
    have hmono : Monotone u := monotone_nat_of_le_succ fun n => by
      rw [hu_succ]; exact (hup _ (huI n)).1.le
    have hbdd : BddAbove (range u) := ⟨v, by rintro _ ⟨n, rfl⟩; exact (huI n).2.le⟩
    set L := ⨆ n, u n
    have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
    have hLv : L ≤ v := ciSup_le fun n => (huI n).2.le
    have hLfix : τ L = L := by
      have h1 : Tendsto (fun n => τ (u n)) atTop (𝓝 (τ L)) :=
        ((hcont τ).tendsto L).comp hlim
      have h2 : Tendsto (fun n => τ (u n)) atTop (𝓝 L) := by
        have := hlim.comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp]; exact hu_succ n
      exact tendsto_nhds_unique h1 h2
    have hLeq : L = v := by
      by_contra hne
      have hLI : L ∈ Ico b v := ⟨(huI 0).1.trans (le_ciSup hbdd 0), lt_of_le_of_ne hLv hne⟩
      have := (hup L hLI).1
      linarith [hLfix ▸ this]
    have htele : ∀ n, H.Ret x (u n) = 1 := tele τ hτ v hτv x
    have hcl := H.isClosed_trivial_snd x
    have := hcl.mem_of_tendsto hlim (Eventually.of_forall htele)
    rwa [hLeq] at this
  · -- `a < b`: the last fixed point below `b`
    set F := {x | σ x = x} ∩ Iic b
    have hFne : F.Nonempty := ⟨a, ha, hab.le⟩
    have hFbdd : BddAbove F := ⟨b, fun x hx => hx.2⟩
    set u0 := sSup F
    have hu0F : u0 ∈ F := (hFix σ).inter isClosed_Iic |>.csSup_mem hFne hFbdd
    have hub : u0 < b := lt_of_le_of_ne hu0F.2 (fun h => hb (h ▸ hu0F.1))
    have hnofix : ∀ x ∈ Ioc u0 b, σ x ≠ x := fun x hx hx' =>
      absurd (le_csSup hFbdd ⟨hx', hx.2⟩) (not_le.mpr hx.1)
    obtain ⟨τ, hτ, hτu, hdown⟩ : ∃ τ ∈ T, τ u0 = u0 ∧ ∀ x ∈ Ioc u0 b, u0 < τ x ∧ τ x < x := by
      have hsign : (∀ x ∈ Ioc u0 b, σ x < x) ∨ (∀ x ∈ Ioc u0 b, x < σ x) := by
        by_contra hc
        push Not at hc
        obtain ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hc
        have hx1' : x < σ x := lt_of_le_of_ne hx1 (fun h => hnofix x hx h.symm)
        have hy1' : σ y < y := lt_of_le_of_ne hy1 (hnofix y hy)
        have hc : ContinuousOn (fun z => σ z - z) (uIcc x y) :=
          ((hcont σ).sub continuous_id).continuousOn
        have h0 : (0 : ℝ) ∈ uIcc (σ x - x) (σ y - y) := by
          rw [mem_uIcc]; right; constructor <;> linarith
        obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc h0
        have hzI : z ∈ Ioc u0 b := by
          rcases le_total x y with hxy | hxy
          · rw [uIcc_of_le hxy] at hz; exact ⟨lt_of_lt_of_le hx.1 hz.1, hz.2.trans hy.2⟩
          · rw [uIcc_of_ge hxy] at hz; exact ⟨lt_of_lt_of_le hy.1 hz.1, hz.2.trans hx.2⟩
        exact hnofix z hzI (by simp only at hz0; linarith)
      rcases hsign with h | h
      · refine ⟨σ, hσ, hu0F.1, fun x hx => ⟨?_, h x hx⟩⟩
        have := σ.strictMono hx.1; rwa [hu0F.1] at this
      · refine ⟨σ⁻¹, T.inv_mem hσ, ?_, fun x hx => ⟨?_, ?_⟩⟩
        · show σ.symm u0 = u0
          rw [OrderIso.symm_apply_eq]; exact hu0F.1.symm
        · show u0 < σ.symm x
          rw [OrderIso.lt_symm_apply, hu0F.1]; exact hx.1
        · show σ.symm x < x
          have := h x hx
          rw [OrderIso.symm_apply_lt]; exact this
    refine ⟨u0, b - u0, by linarith, Or.inl fun x hx => ?_⟩
    have hxI : x ∈ Ioc u0 b := ⟨hx.1, by linarith [hx.2]⟩
    set u : ℕ → ℝ := fun n => (τ ^ n) x
    have hu_succ : ∀ n, u (n + 1) = τ (u n) := fun n => by simp [u, pow_succ']
    have huI : ∀ n, u n ∈ Ioc u0 b := by
      intro n
      induction n with
      | zero => simpa [u] using hxI
      | succ n ih =>
        rw [hu_succ]
        exact ⟨(hdown _ ih).1, (hdown _ ih).2.le.trans ih.2⟩
    have hanti : Antitone u := antitone_nat_of_succ_le fun n => by
      rw [hu_succ]; exact (hdown _ (huI n)).2.le
    have hbdd : BddBelow (range u) := ⟨u0, by rintro _ ⟨n, rfl⟩; exact (huI n).1.le⟩
    set L := ⨅ n, u n
    have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
    have hLu : u0 ≤ L := le_ciInf fun n => (huI n).1.le
    have hLfix : τ L = L := by
      have h1 : Tendsto (fun n => τ (u n)) atTop (𝓝 (τ L)) :=
        ((hcont τ).tendsto L).comp hlim
      have h2 : Tendsto (fun n => τ (u n)) atTop (𝓝 L) := by
        have := hlim.comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp]; exact hu_succ n
      exact tendsto_nhds_unique h1 h2
    have hLeq : L = u0 := by
      by_contra hne
      have hLI : L ∈ Ioc u0 b := ⟨lt_of_le_of_ne hLu (Ne.symm hne), (ciInf_le hbdd 0).trans (huI 0).2⟩
      have := (hdown L hLI).2
      linarith [hLfix ▸ this]
    -- `Ret (τ^n x) x = 1`, hence `Ret u0 x = 1`
    have htele : ∀ n, H.Ret (u n) x = 1 := fun n => by
      rw [H.ret_symm, tele τ hτ u0 hτu x n, inv_one]
    have hcl := H.isClosed_trivial_fst x
    have := hcl.mem_of_tendsto hlim (Eventually.of_forall htele)
    rwa [hLeq] at this

/-- **Trivial versus nontrivial return.** Either the return is trivial on every segment, or the
group `T` of unmarked translations of the history acts freely. -/
theorem trivial_or_free (htrans : ∀ a b, ∃ σ ∈ T, σ a = b)
    (hinv : ∀ σ ∈ T, ∀ a b, H.Ret (σ a) (σ b) = H.Ret a b) :
    (∀ a b, H.Ret a b = 1) ∨ (∀ σ ∈ T, ∀ a, σ a = a → σ = 1) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a₀, b₀, hne⟩, ⟨σ, hσ, a, ha, hσ1⟩⟩ := hc
  obtain ⟨e, δ, hδ, hloc⟩ := H.local_trivial_of_fixed T hinv hσ hσ1 ha
  apply hne
  rcases hloc with hR | hL
  · refine H.trivial_of_local_right (fun p => ?_) a₀ b₀
    obtain ⟨τ, hτ, hτe⟩ := htrans e p
    refine ⟨τ (e + δ) - p, by rw [← hτe]; linarith [τ.strictMono (show e < e + δ by linarith)],
      fun x hx => ?_⟩
    have hx' : τ.symm x ∈ Ioo e (e + δ) := by
      constructor
      · rw [OrderIso.lt_symm_apply, hτe]; exact hx.1
      · rw [OrderIso.symm_apply_lt]; linarith [hx.2]
    have := hinv τ hτ e (τ.symm x)
    rw [hτe, OrderIso.apply_symm_apply] at this
    rw [this, hR _ hx']
  · refine H.trivial_of_local_left (fun p => ?_) a₀ b₀
    obtain ⟨τ, hτ, hτe⟩ := htrans e p
    refine ⟨p - τ (e - δ), by rw [← hτe]; linarith [τ.strictMono (show e - δ < e by linarith)],
      fun x hx => ?_⟩
    have hx' : τ.symm x ∈ Ioo (e - δ) e := by
      constructor
      · rw [OrderIso.lt_symm_apply]; linarith [hx.1]
      · rw [OrderIso.symm_apply_lt, hτe]; exact hx.2
    have := hinv τ hτ (τ.symm x) e
    rw [hτe, OrderIso.apply_symm_apply] at this
    rw [this, hL _ hx']

/-- **The one-parameter group of the history return** (equation `qeghistoryreflexiveidentity`).
In the nontrivial case, with Hölder's theorem, there is an additive coordinate `t` of the history
and a strongly continuous one-parameter group `R` with `Ret a b = R (t b - t a)`; reversal reads
the same return with `t ↦ -t`. -/
theorem one_parameter_group (hH : Cited.HoelderLine) (htrans : ∀ a b, ∃ σ ∈ T, σ a = b)
    (hinv : ∀ σ ∈ T, ∀ a b, H.Ret (σ a) (σ b) = H.Ret a b) :
    ∃ (t : ℝ ≃o ℝ) (R : ℝ → Equiv.Perm W), (∀ a b, H.Ret a b = R (t b - t a)) ∧
      R 0 = 1 ∧ (∀ s u, R (s + u) = R s * R u) ∧ (∀ s, R (-s) = (R s)⁻¹) ∧
      (∀ w, Continuous fun s => R s w) := by
  rcases H.trivial_or_free T htrans hinv with htriv | hfree
  · refine ⟨OrderIso.refl ℝ, fun _ => 1, fun a b => htriv a b, rfl, fun _ _ => by simp,
      fun _ => by simp, fun w => continuous_const⟩
  obtain ⟨φ, hφ⟩ := hH T hfree htrans
  -- every translation amount occurs
  have hall : ∀ c : ℝ, ∃ σ ∈ T, ∀ x, φ (σ x) = φ x + c := fun c => by
    obtain ⟨σ, hσ, hσx⟩ := htrans (φ.symm 0) (φ.symm c)
    obtain ⟨c', hc'⟩ := hφ σ hσ
    have := hc' (φ.symm 0)
    rw [hσx, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, zero_add] at this
    exact ⟨σ, hσ, fun x => by rw [hc' x, this]⟩
  set R : ℝ → Equiv.Perm W := fun s => H.Ret (φ.symm 0) (φ.symm s)
  have hret : ∀ a b, H.Ret a b = R (φ b - φ a) := fun a b => by
    obtain ⟨σ, hσ, hσx⟩ := hall (φ a)
    have h1 : σ (φ.symm 0) = a := by
      apply φ.injective; rw [hσx, OrderIso.apply_symm_apply, zero_add]
    have h2 : σ (φ.symm (φ b - φ a)) = b := by
      apply φ.injective; rw [hσx, OrderIso.apply_symm_apply]; ring
    show H.Ret a b = H.Ret (φ.symm 0) (φ.symm (φ b - φ a))
    calc H.Ret a b = H.Ret (σ (φ.symm 0)) (σ (φ.symm (φ b - φ a))) := by rw [h1, h2]
      _ = _ := hinv σ hσ _ _
  have hR0 : R 0 = 1 := H.ret_self _
  have hadd : ∀ s u, R (s + u) = R s * R u := fun s u => by
    have h := H.comp (φ.symm 0) (φ.symm u) (φ.symm (s + u))
    rw [hret (φ.symm u) (φ.symm (s + u))] at h
    simp only [OrderIso.apply_symm_apply, add_sub_cancel_right] at h
    exact h
  refine ⟨φ, R, hret, hR0, hadd, fun s => ?_, fun w => ?_⟩
  · have := hadd (-s) s
    rw [neg_add_cancel, hR0] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  · exact (H.cont w).comp (Continuous.prodMk continuous_const φ.symm.continuous)

end HistoryReturn

/-- **A return preserves recorded data.** When a Hessian `H` is recorded at a stage (fixed by its
automorphisms), every invertible return that is an automorphism of the complete data preserves
it: a return delivering `T^*H ≠ H` would replace the recorded `H`. -/
theorem return_preserves_recorded {G X : Type*} [Group G] [MulAction G X] (S : Stage G) {H : X}
    (hH : Physical S H) {T : G} (hT : T ∈ S.Aut) : T • H = H :=
  hH T hT

end QEG.PaperI
