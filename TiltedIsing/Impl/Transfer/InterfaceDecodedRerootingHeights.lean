-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecodedRerooting

/-! # From local convergence of the `S(0)`-rooted histories to local convergence of the heights

Eq. (6.19) [`eq:palm-reference-slopes`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`].  The local limit of the
histories rerooted by the decoded integer (`InterfaceDecodedRerooting.lean`) gives the local limit
of the `S(0)=0`-rooted height laws of the original interface, provided the sorting field `S = T₃ I`
is a graph configuration almost surely under the finite-volume laws and under the limit: on graph
configurations the event `{S(x) = η(x), x ∈ A}` is the cylinder event of the sorting field on the
two cubes `(x, η(x) - 1)`, `(x, η(x))` over `x ∈ A`, which is a finite disjoint union of cylinders of
the four fields.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped ENNReal

/-! ## Graph configurations -/

theorem measurableSet_interfaceSortingGraph :
    MeasurableSet {h : InterfacePhysicalHistory | IsGraphConfiguration h.sorting} := by
  have : {h : InterfacePhysicalHistory | IsGraphConfiguration h.sorting} =
      ⋂ x : ℤ × ℤ, ⋂ z : ℤ, {h | h.sorting (x.1, x.2, z) =
        decide (z < TiltedIsing.columnHeight h.sorting x)} := by
    ext h
    simp [IsGraphConfiguration]
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun z => ?_
  have h1 : Measurable (fun h : InterfacePhysicalHistory => h.sorting (x.1, x.2, z)) :=
    (measurable_pi_apply _).comp measurable_interfacePhysicalHistory_sorting
  have h2 : Measurable (fun h : InterfacePhysicalHistory =>
      decide (z < TiltedIsing.columnHeight h.sorting x)) :=
    (measurable_from_top (f := fun k : ℤ => decide (z < k))).comp
      ((measurable_columnHeight_cube x).comp measurable_interfacePhysicalHistory_sorting)
  exact measurableSet_eq_fun h1 h2

/-- Graph configurations are preserved by vertical rerooting. -/
theorem isGraphConfiguration_interfaceHistoryRerootField (k : ℤ) {f : Cube → Bool}
    (hf : IsGraphConfiguration f) : IsGraphConfiguration (interfaceHistoryRerootField k f) := by
  intro x z
  have hends : HasEnds (fun z => f (x.1, x.2, z)) := by
    have : (fun z => f (x.1, x.2, z)) = fun z : ℤ => decide (z < TiltedIsing.columnHeight f x) :=
      funext fun z => hf x z
    rw [this]
    exact hasEnds_graphColumn _
  rw [columnHeight_interfaceHistoryRerootField k f x hends]
  simp only [interfaceHistoryRerootField]
  rw [hf x (z + k), decide_eq_decide]
  omega

/-- Under the origin rerooting by the decoded integer, the origin column has height `0`. -/
theorem columnHeight_rerootBySorting_origin {h : InterfacePhysicalHistory}
    (hg : IsGraphConfiguration h.sorting) :
    TiltedIsing.columnHeight (interfaceHistoryRerootBySorting h).sorting (0, 0) = 0 := by
  have hends : HasEnds (fun z => h.sorting ((0 : ℤ × ℤ).1, (0 : ℤ × ℤ).2, z)) := by
    have : (fun z => h.sorting ((0 : ℤ × ℤ).1, (0 : ℤ × ℤ).2, z)) =
        fun z : ℤ => decide (z < TiltedIsing.columnHeight h.sorting (0, 0)) :=
      funext fun z => hg (0, 0) z
    rw [this]
    exact hasEnds_graphColumn _
  simp only [interfaceHistoryRerootBySorting]
  rw [columnHeight_interfaceHistoryRerootField _ _ (0, 0) (by simpa using hends)]
  ring

/-- The `S(0)=0` rooting is a.s. preserved: the rerooted history is a graph history with
`S(0) = 0`. -/
theorem ae_graph_rootedBySorting (μ : Measure InterfacePhysicalHistory)
    (hg : ∀ᵐ h ∂μ, IsGraphConfiguration h.sorting) :
    ∀ᵐ h ∂(μ.map interfaceHistoryRerootBySorting),
      IsGraphConfiguration h.sorting ∧ TiltedIsing.columnHeight h.sorting (0, 0) = 0 := by
  have hmeas : MeasurableSet {h : InterfacePhysicalHistory |
      IsGraphConfiguration h.sorting ∧ TiltedIsing.columnHeight h.sorting (0, 0) = 0} :=
    measurableSet_interfaceSortingGraph.inter
      ((measurable_columnHeight_cube (0, 0)).comp measurable_interfacePhysicalHistory_sorting
        (measurableSet_singleton 0))
  rw [ae_map_iff measurable_interfaceHistoryRerootBySorting.aemeasurable hmeas]
  filter_upwards [hg] with h hh
  exact ⟨isGraphConfiguration_interfaceHistoryRerootField _ hh,
    columnHeight_rerootBySorting_origin hh⟩

/-- Sorting preserves the column height. -/
theorem interfaceColumnHeight_tetris_two {σ : Cube → Bool} (hσ : HasFiberEnds 2 σ) (x : ℤ × ℤ) :
    TiltedIsing.columnHeight (tetris 2 σ) x = TiltedIsing.columnHeight σ x := by
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  exact tetris_preserves_charge 2 σ hσ (x.1, x.2, 0)

/-- A.s. graph sorting field for a history law carrying the source identities with fiber ends. -/
theorem ae_graph_of_sourceValid (μ : Measure InterfacePhysicalHistory)
    (hv : ∀ᵐ h ∂μ, InterfacePhysicalHistorySourceValid h) :
    ∀ᵐ h ∂μ, IsGraphConfiguration h.sorting := by
  filter_upwards [hv] with h hh
  rw [← hh.1.1]
  exact tetris_vertical_graph h.interface hh.2.1

/-! ## Gibbs laws of roots are supported on graph histories -/

theorem gibbsLaw_compl_eq_zero {α γ : Type*} [MeasurableSpace γ] (S : Set α) (E : α → ℝ)
    (obs : α → γ) (β : ℝ) {T : Set γ} (hT : MeasurableSet T) (h : ∀ a ∈ S, obs a ∈ T) :
    TiltedIsing.gibbsLaw S E obs β Tᶜ = 0 := by
  unfold TiltedIsing.gibbsLaw
  rw [Measure.smul_apply, Measure.sum_apply _ hT.compl]
  have : ∀ a : S, (ENNReal.ofReal (Real.exp (-β * E a)) • Measure.dirac (obs a)) Tᶜ = 0 := by
    intro a
    rw [Measure.smul_apply, Measure.dirac_apply' _ hT.compl]
    have : obs a ∉ Tᶜ := fun hc => hc (h a a.2)
    simp [Set.indicator_of_notMem this]
  rw [tsum_congr this]
  simp

theorem interfacePhysicalHistoryLawSequence_ae_graph {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) :
    ∀ᵐ h ∂(interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n),
      IsGraphConfiguration h.sorting := by
  have key : ∀ {n' Θ₁ Θ₂ : ℕ+} (E : PhysicalInterfaceRoot n' Θ₁ Θ₂ → ℝ),
      ∀ᵐ h ∂(TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n' Θ₁ Θ₂)) E
        interfacePhysicalHistoryOfRoot β), IsGraphConfiguration h.sorting := by
    intro n' Θ₁ Θ₂ E
    rw [ae_iff]
    have := gibbsLaw_compl_eq_zero (Set.univ : Set (PhysicalInterfaceRoot n' Θ₁ Θ₂)) E
      interfacePhysicalHistoryOfRoot β measurableSet_interfaceSortingGraph (fun I _ => by
        obtain ⟨N, hN, _⟩ := I.1.2
        exact tetris_vertical_graph I.1.1 (hasFiberEnds_of_tiltedConfigs n' Θ₁ Θ₂ N I.1.1 hN 2))
    exact this
  unfold interfacePhysicalHistoryLawSequence
  split_ifs with hn
  · exact key _
  · exact key _

/-! ## The sorting-only cylinder as a finite disjoint union of cylinders -/

/-- A cylinder event of the sorting field alone. -/
def interfaceSortingCylinder (W : Finset Cube) (s : Cube → Bool) : Set InterfacePhysicalHistory :=
  {h | ∀ c ∈ W, h.sorting c = s c}

/-- The four-field cylinder over `W` with prescribed sorting `s` and prescribed values `ι` of the
other three fields. -/
def interfaceSortingCylinderPiece (W : Finset Cube) (s : Cube → Bool)
    (ι : W → Bool × Bool × Bool) : Set InterfacePhysicalHistory :=
  interfacePhysicalHistoryCylinder W (fun c =>
    if hc : c ∈ W then ((ι ⟨c, hc⟩).1, s c, (ι ⟨c, hc⟩).2.1, (ι ⟨c, hc⟩).2.2)
    else (false, false, false, false))

theorem interfaceSortingCylinder_eq_iUnion (W : Finset Cube) (s : Cube → Bool) :
    interfaceSortingCylinder W s =
      ⋃ ι ∈ (Finset.univ : Finset (W → Bool × Bool × Bool)),
        interfaceSortingCylinderPiece W s ι := by
  ext h
  simp only [interfaceSortingCylinder, interfaceSortingCylinderPiece,
    interfacePhysicalHistoryCylinder, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
    exists_prop, true_and]
  constructor
  · intro hs
    refine ⟨fun c => (h.interface c.1, h.middle c.1, h.reference c.1), fun c hc => ?_⟩
    simp [hc, hs c hc]
  · rintro ⟨ι, hι⟩ c hc
    have := hι c hc
    simp only [hc, dite_true, Prod.mk.injEq] at this
    exact this.2.1

theorem interfaceSortingCylinderPiece_disjoint (W : Finset Cube) (s : Cube → Bool) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (W → Bool × Bool × Bool)))
      (interfaceSortingCylinderPiece W s) := by
  intro ι _ ι' _ hne
  refine Set.disjoint_left.mpr fun h h1 h2 => hne ?_
  funext c
  have a := h1 c.1 c.2
  have b := h2 c.1 c.2
  simp only [c.2, dite_true] at a b
  have := a.symm.trans b
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 (Prod.ext this.2.2.1 this.2.2.2)

theorem measurableSet_interfaceSortingCylinderPiece (W : Finset Cube) (s : Cube → Bool)
    (ι : W → Bool × Bool × Bool) : MeasurableSet (interfaceSortingCylinderPiece W s ι) :=
  measurableSet_interfacePhysicalHistoryCylinder _ _

/-- Local convergence of the histories gives convergence of sorting-only cylinders. -/
theorem interfaceSortingCylinder_tendsto
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (ν : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q ν) (W : Finset Cube) (s : Cube → Bool) :
    Tendsto (fun n => Q n (interfaceSortingCylinder W s)) atTop
      (𝓝 (ν (interfaceSortingCylinder W s))) := by
  have hsum : ∀ μ : Measure InterfacePhysicalHistory,
      μ (interfaceSortingCylinder W s) =
        ∑ ι ∈ (Finset.univ : Finset (W → Bool × Bool × Bool)),
          μ (interfaceSortingCylinderPiece W s ι) := by
    intro μ
    rw [interfaceSortingCylinder_eq_iUnion]
    exact measure_biUnion_finset (interfaceSortingCylinderPiece_disjoint W s)
      (fun ι _ => measurableSet_interfaceSortingCylinderPiece W s ι)
  simp_rw [hsum]
  exact tendsto_finset_sum _ fun ι _ => hloc W _

/-! ## Heights -/

/-- The window of the sorting cylinder representing the height event `S = η` on `A`. -/
def interfaceHeightWindow (A : Finset (ℤ × ℤ)) (η : ℤ × ℤ → ℤ) : Finset Cube :=
  A.biUnion fun x => {(x.1, x.2, η x - 1), (x.1, x.2, η x)}

/-- The sorting pattern of the graph column of height `η`. -/
def interfaceHeightPattern (η : ℤ × ℤ → ℤ) : Cube → Bool :=
  fun c => decide (c.2.2 < η (c.1, c.2.1))

theorem graph_height_iff {f : Cube → Bool} (hg : IsGraphConfiguration f) (A : Finset (ℤ × ℤ))
    (η : ℤ × ℤ → ℤ) :
    (∀ x ∈ A, TiltedIsing.columnHeight f x = η x) ↔
      ∀ c ∈ interfaceHeightWindow A η, f c = interfaceHeightPattern η c := by
  constructor
  · intro h c hc
    simp only [interfaceHeightWindow, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hc
    obtain ⟨x, hx, rfl | rfl⟩ := hc
    · rw [hg x, h x hx]; rfl
    · rw [hg x, h x hx]; rfl
  · intro h x hx
    have h1 := h (x.1, x.2, η x - 1) (by
      simp only [interfaceHeightWindow, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨x, hx, Or.inl rfl⟩)
    have h2 := h (x.1, x.2, η x) (by
      simp only [interfaceHeightWindow, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨x, hx, Or.inr rfl⟩)
    rw [hg x] at h1 h2
    simp only [interfaceHeightPattern, decide_eq_decide, Prod.mk.eta] at h1 h2
    have a : η x - 1 < TiltedIsing.columnHeight f x := h1.mpr (by omega)
    have b : ¬ η x < TiltedIsing.columnHeight f x := fun hh => (by
      have := h2.mp hh
      omega)
    omega

/-- The height event of the sorting field agrees almost surely with the sorting cylinder, under any
measure for which the sorting field is almost surely a graph configuration. -/
theorem interfaceHeightEvent_ae_eq (μ : Measure InterfacePhysicalHistory)
    (hg : ∀ᵐ h ∂μ, IsGraphConfiguration h.sorting) (A : Finset (ℤ × ℤ)) (η : ℤ × ℤ → ℤ) :
    {h : InterfacePhysicalHistory | ∀ x ∈ A, TiltedIsing.columnHeight h.sorting x = η x}
      =ᵐ[μ] interfaceSortingCylinder (interfaceHeightWindow A η) (interfaceHeightPattern η) := by
  filter_upwards [hg] with h hh
  exact propext (graph_height_iff hh A η)

/-- Local convergence of the histories with almost surely graph sorting field gives local
convergence of the sorting heights (the finite-volume laws and the limit being graph a.s.). -/
theorem interfaceSortingHeight_convergesLocally
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (ν : Measure InterfacePhysicalHistory)
    (hQ : ∀ n, ∀ᵐ h ∂(Q n), IsGraphConfiguration h.sorting)
    (hν : ∀ᵐ h ∂ν, IsGraphConfiguration h.sorting)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q ν) :
    TiltedIsing.ConvergesLocally (fun n => (Q n).map (interfacePhysicalHistoryHeight 0))
      (ν.map (interfacePhysicalHistoryHeight 0)) := by
  intro A η
  have hev : {h : ℤ × ℤ → ℤ | ∀ x ∈ A, h x = η x} =
      ⋂ x ∈ A, (fun h : ℤ × ℤ → ℤ => h x) ⁻¹' {η x} := by
    ext h
    simp
  have hmeas : MeasurableSet {h : ℤ × ℤ → ℤ | ∀ x ∈ A, h x = η x} := by
    rw [hev]
    exact Finset.measurableSet_biInter A fun x _ =>
      (measurable_pi_apply x) (measurableSet_singleton _)
  have hpre : ∀ μ : Measure InterfacePhysicalHistory,
      μ.map (interfacePhysicalHistoryHeight 0) {h | ∀ x ∈ A, h x = η x} =
        μ {h : InterfacePhysicalHistory |
          ∀ x ∈ A, TiltedIsing.columnHeight h.sorting x = η x} := by
    intro μ
    rw [Measure.map_apply (measurable_interfacePhysicalHistoryHeight 0) hmeas]
    rfl
  simp_rw [hpre]
  rw [measure_congr (interfaceHeightEvent_ae_eq ν hν A η)]
  have := interfaceSortingCylinder_tendsto Q ν hloc (interfaceHeightWindow A η)
    (interfaceHeightPattern η)
  refine this.congr (fun n => ?_)
  exact (measure_congr (interfaceHeightEvent_ae_eq (Q n) (hQ n) A η)).symm

end TiltedIsing.Impl.Transfer

end
