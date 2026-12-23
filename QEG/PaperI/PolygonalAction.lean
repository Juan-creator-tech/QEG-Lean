module

public import QEG.PaperI.Model
public import QEG.PaperI.GlobalAction

/-!
# Paper I, Theorem «Sequential neutrality and the lifted action»: the single-valued action

On a connected open set `U` of regular configurations, every closed polygonal history has zero
circulation (`poly_circulation_zero`, from `CarrierModel.circ_zero`, a consequence of the postulate): the periods of
the response vanish. The accumulated response along polygonal histories from a reference state is
therefore independent of the history (`polyInt_path_indep`), every point of `U` is reached by one
(`polygonal_reach`), and the resulting functional is single valued with `D𝒮 = 𝓔` on all of `U`
(`single_valued_action`), unique up to one additive normalization.
-/

@[expose] public section

namespace QEG.PaperI

open Set Metric

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem polyInt_join (𝓔 : C → C →L[ℝ] ℝ) :
    ∀ (l m : List C), l.getLast? = m.head? → polyInt 𝓔 (l ++ m.tail) = polyInt 𝓔 l + polyInt 𝓔 m
  | [], m, h => by
    cases m with
    | nil => simp [polyInt]
    | cons a m => simp at h
  | [a], m, h => by
    cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at h
      subst h; simp [polyInt]
  | a :: b :: r, m, h => by
    have ih := polyInt_join 𝓔 (b :: r) m (by simpa using h)
    simp only [List.cons_append] at ih ⊢
    simp only [polyInt, ih]; ring

theorem polySeg_join (S : Set C) :
    ∀ (l m : List C), l.getLast? = m.head? → PolySeg S l → PolySeg S m → PolySeg S (l ++ m.tail)
  | [], m, h, _, _ => by
    cases m with
    | nil => simp [PolySeg]
    | cons a m => simp at h
  | [a], m, h, _, hm => by
    cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at h
      subst h; simpa using hm
  | a :: b :: r, m, h, hl, hm => by
    have ih := polySeg_join S (b :: r) m (by simpa using h) hl.2 hm
    simp only [List.cons_append] at ih ⊢
    exact ⟨hl.1, ih⟩

theorem head?_join {l m : List C} (hl : l ≠ []) : (l ++ m.tail).head? = l.head? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => simp

theorem getLast?_join {l m : List C} (h : l.getLast? = m.head?) :
    (l ++ m.tail).getLast? = m.getLast? := by
  cases m with
  | nil => simp at h ⊢; exact h
  | cons b m =>
    cases m with
    | nil => simpa using h
    | cons c m =>
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (show (c :: m).getLast? ≠ none by simp)
      simp [List.getLast?_append, hv]

/-- A polygonal history from `x` to `y` with all edges in `U`. -/
def PolyPath (U : Set C) (x y : C) (l : List C) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧ PolySeg U l

theorem PolyPath.extend {U : Set C} {x y z : C} {l : List C} (hl : PolyPath U x y l)
    (hyz : segment ℝ y z ⊆ U) : PolyPath U x z (l ++ [y, z].tail) := by
  obtain ⟨h1, h2, h3⟩ := hl
  have hne : l ≠ [] := by rintro rfl; simp at h1
  refine ⟨by rw [head?_join hne, h1], by rw [getLast?_join (by simpa using h2)]; simp, ?_⟩
  exact polySeg_join U l [y, z] (by simpa using h2) h3 ⟨hyz, trivial⟩

theorem polyInt_extend (𝓔 : C → C →L[ℝ] ℝ) {U : Set C} {x y : C} {l : List C}
    (hl : PolyPath U x y l) (z : C) :
    polyInt 𝓔 (l ++ [y, z].tail) = polyInt 𝓔 l + segInt 𝓔 y z := by
  rw [polyInt_join 𝓔 l [y, z] (by simpa using hl.2.1)]; simp [polyInt]

/-- **Path independence from the vanishing periods.** -/
theorem polyInt_path_indep (𝓔 : C → C →L[ℝ] ℝ) (U : Set C)
    (hrec : ∃ f : Multiset (Sym2 C) → ℝ, ∀ l : List C, l.head? = l.getLast? → PolySeg U l →
      polyInt 𝓔 l = f ↑(Carrier.histDist l))
    {x y : C} {l₁ l₂ : List C} (h₁ : PolyPath U x y l₁) (h₂ : PolyPath U x y l₂) :
    polyInt 𝓔 l₁ = polyInt 𝓔 l₂ := by
  obtain ⟨a1, b1, c1⟩ := h₁
  obtain ⟨a2, b2, c2⟩ := h₂
  have hne : l₁ ≠ [] := by rintro rfl; simp at a1
  have hm : l₁.getLast? = l₂.reverse.head? := by rw [List.head?_reverse, b1, b2]
  have hloop := poly_circulation_zero 𝓔 U hrec (l := l₁ ++ l₂.reverse.tail)
    (by rw [head?_join hne, getLast?_join hm, List.getLast?_reverse, a1, a2])
    (polySeg_join U l₁ l₂.reverse hm c1 ((polySeg_reverse U l₂).mpr c2))
  rw [polyInt_join 𝓔 _ _ hm, polyInt_reverse] at hloop
  linarith

/-- **Every point of a connected open set is reached by a polygonal history.** -/
theorem polygonal_reach {U : Set C} (hUo : IsOpen U) (hU : IsConnected U) {x : C} (hx : x ∈ U) :
    ∀ y ∈ U, ∃ l, PolyPath U x y l := by
  set A := {y | ∃ l, PolyPath U x y l}
  have hA : ∀ y ∈ U, ∀ r > 0, ball y r ⊆ U → ∀ z ∈ ball y r, (y ∈ A ↔ z ∈ A) := by
    intro y hy r hr hb z hz
    have hyz : segment ℝ y z ⊆ U := ((convex_ball y r).segment_subset (mem_ball_self hr) hz).trans hb
    have hzy : segment ℝ z y ⊆ U := by rw [segment_symm]; exact hyz
    exact ⟨fun ⟨l, hl⟩ => ⟨_, hl.extend hyz⟩, fun ⟨l, hl⟩ => ⟨_, hl.extend hzy⟩⟩
  have huo : IsOpen (U ∩ A) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hy, hyA⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hUo y hy
    exact ⟨r, hr, fun z hz => ⟨hb hz, (hA y hy r hr hb z hz).mp hyA⟩⟩
  have hvo : IsOpen (U ∩ Aᶜ) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hy, hyA⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hUo y hy
    exact ⟨r, hr, fun z hz => ⟨hb hz, fun hzA => hyA ((hA y hy r hr hb z hz).mpr hzA)⟩⟩
  intro y hy
  by_contra hyA
  have := hU.isPreconnected (U ∩ A) (U ∩ Aᶜ) huo hvo
    (fun z hz => by by_cases h : z ∈ A; exacts [Or.inl ⟨hz, h⟩, Or.inr ⟨hz, h⟩])
    ⟨x, hx, hx, ⟨[x], by simp [PolyPath, PolySeg]⟩⟩ ⟨y, hy, hy, hyA⟩
  obtain ⟨z, -, ⟨-, hzA⟩, ⟨-, hzA'⟩⟩ := this
  exact hzA' hzA

/-- **The canonical one-form `p dq` is even under history reversal** (remark of Theorem «Sequential
neutrality and the lifted action»): reversal acts on phase space by `(q, p) ↦ (q, −p)` together with
the reversal of the orbit, and `∮ p dq` is unchanged; whereas the circulation of a one-form on
configuration space is odd under reversal (`segInt_reverse`, `polyInt_reverse`). -/
theorem pdq_even (q p q' : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, (-p (1 - t)) * (-q' (1 - t)) = ∫ t in (0 : ℝ)..1, p t * q' t := by
  have := intervalIntegral.integral_comp_sub_left (fun s => p s * q' s) (a := 0) (b := 1) (1 : ℝ)
  simp only [sub_zero, sub_self] at this
  simp only [neg_mul_neg]
  exact this

namespace CarrierModel

variable (M : CarrierModel)

/-- **Theorem «Sequential neutrality and the lifted action»: the action is single valued.** On a
connected open set of regular configurations the closed polygonal histories have zero circulation
(the periods of the response vanish), so the accumulated response from a reference state is
independent of the history and defines one functional `𝒮` with `D𝒮 = 𝓔` at every point; it is
unique up to one additive normalization. -/
theorem single_valued_action (U : Set M.Cfg) (hUo : IsOpen U) (hU : IsConnected U)
    (hUR : U ⊆ M.Reg) :
    ∃ S : M.Cfg → ℝ, (∀ G ∈ U, HasFDerivAt S (M.resp G) G) ∧
      ∀ S' : M.Cfg → ℝ, (∀ G ∈ U, HasFDerivAt S' (M.resp G) G) → ∃ c, ∀ G ∈ U, S' G = S G + c := by
  classical
  obtain ⟨x, hx⟩ := hU.nonempty
  have hrec : ∃ f : Multiset (Sym2 M.Cfg) → ℝ, ∀ l : List M.Cfg, l.head? = l.getLast? →
      PolySeg U l → polyInt M.resp l = f ↑(Carrier.histDist l) := by
    obtain ⟨f, hf⟩ := M.circ_recorded
    refine ⟨f, fun l hcl hs => hf l hcl ?_⟩
    clear hcl
    induction l with
    | nil => trivial
    | cons a l ih =>
      cases l with
      | nil => trivial
      | cons b l => exact ⟨hs.1.trans hUR, ih hs.2⟩
  set S : M.Cfg → ℝ := fun y => if h : ∃ l, PolyPath U x y l then polyInt M.resp h.choose else 0
  have hS : ∀ y l, PolyPath U x y l → S y = polyInt M.resp l := by
    intro y l hl
    have h : ∃ l, PolyPath U x y l := ⟨l, hl⟩
    simp only [S, dif_pos h]
    exact polyInt_path_indep M.resp U hrec h.choose_spec hl
  have hcirc : ∀ a b c, segment ℝ a b ⊆ M.Reg → segment ℝ b c ⊆ M.Reg → segment ℝ c a ⊆ M.Reg →
      triCirc M.resp (a, b, c) = 0 := fun a b c h1 h2 h3 =>
    carrier_circulation_zero_seg M.resp M.Reg (triangle_recorded M.resp M.Reg M.circ_recorded)
      h1 h2 h3
  have hder : ∀ G ∈ U, HasFDerivAt S (M.resp G) G := by
    intro G hG
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hUo G hG
    obtain ⟨l, hl⟩ := polygonal_reach hUo hU hx G hG
    have hloc := history_action_exists Metric.isOpen_ball
      ((convex_ball G r).starConvex (mem_ball_self hr)) (mem_ball_self hr) M.resp
      (M.resp_cont.mono (hb.trans hUR))
      (fun a b c ha hb' hc => hcirc a b c (ha.trans (hb.trans hUR)) (hb'.trans (hb.trans hUR))
        (hc.trans (hb.trans hUR))) G (mem_ball_self hr)
    have heq : (fun z => S G + segInt M.resp G z) =ᶠ[nhds G] S := by
      filter_upwards [ball_mem_nhds G hr] with z hz
      have hGz : segment ℝ G z ⊆ U := ((convex_ball G r).segment_subset (mem_ball_self hr) hz).trans hb
      rw [hS z _ (hl.extend hGz), polyInt_extend M.resp hl, hS G l hl]
    exact (hloc.const_add (S G)).congr_of_eventuallyEq heq.symm
  refine ⟨S, hder, fun S' hS' => ?_⟩
  exact global_action_unique U hUo hU S' S M.resp hS' hder

/-- **Every closed regular history has zero circulation** (Theorem «Reciprocal response», l. 1742-1760): along a closed
`C¹` history in a connected open set of regular configurations, the response accumulated is zero. The action of
`single_valued_action` has derivative the response, so the circulation is the increment of the action between the
two ends (fundamental theorem of calculus), which coincide. -/
theorem closed_history_circulation (U : Set M.Cfg) (hUo : IsOpen U) (hU : IsConnected U) (hUR : U ⊆ M.Reg)
    (γ : ℝ → M.Cfg) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) (hcl : γ 0 = γ 1) :
    ∫ t in (0 : ℝ)..1, M.resp (γ t) (deriv γ t) = 0 := by
  obtain ⟨S, hS, -⟩ := M.single_valued_action U hUo hU hUR
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (S ∘ γ) (M.resp (γ t) (deriv γ t)) t := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hS _ (hγU t ht)).comp_hasDerivAt t ((hγ.differentiable one_ne_zero) t).hasDerivAt
  have hcont : ContinuousOn (fun t => M.resp (γ t) (deriv γ t)) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t => M.resp (γ t)) (Set.Icc (0 : ℝ) 1) :=
      M.resp_cont.comp hγ.continuous.continuousOn fun t ht => hUR (hγU t ht)
    exact h1.clm_apply (hγ.continuous_deriv le_rfl).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  simp [hcl]

end CarrierModel

end QEG.PaperI
