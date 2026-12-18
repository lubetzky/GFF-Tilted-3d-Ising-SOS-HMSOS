-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalRestrictedHistoryChart

/-! # The physical restricted SOS law on the common chart

The chart reindexing preserves the complete type weight and therefore
transports the actual normalized periodic SOS restricted law to the
planar restricted kernel.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

local instance sosRestrictedChartLawTileDecidableEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

variable {n a b : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r)

/-- The chart equivalence permutes the factors of the complete physical product. -/
theorem sosPhysicalRestrictedHistoryChart_weight
    (d : SosPeriodicLiftedWindowHistory B φ hφ Ω) :
    sosPeriodicLiftedWindowWeight B φ hφ Ω d =
      Overlap.TypeGas.familyWeight (sosOverlapGasCarrier B φ hφ)
        (sosOverlapGasActivity B φ hφ)
        (sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb d).val := by
  let ψ := planarHistory_reference φ hφ
  let e := sosChartProjectCollections (n := n) (a := a) (b := b) ψ Ω hΩ center r hn hb
  let f := sosChartProjectPresentPatterns ψ Ω hΩ center r hn hb d.1 (n := n) (a := a) (b := b)
  let α := SosOverlapComponentAt B φ hφ
  let p := Equiv.piCongrLeft (fun P : ↥(e d.1).val => α P.val) f
  let z : {x : SosPeriodicDecoratedCollection B φ hφ // ∀ P ∈ x.1.val,
      P ⊆ Ω.image (projectPeriodicTile n a b)} :=
    sosChartNaturalCollections B φ hφ (Ω.image (projectPeriodicTile n a b))
      ⟨e d.1, p d.2⟩
  let w : DecoratedOverlapType α → ENNReal := fun x => sosOverlapGasActivity B φ hφ x
  change _ = ∏ x ∈ (decoratedOverlapFamily α z.val).val, w x
  rw [decoratedOverlapFamily_weight α z.val w]
  calc
    sosPeriodicLiftedWindowWeight B φ hφ Ω d =
        ∏ Q : ↥(e d.1).val, ENNReal.ofReal (Real.exp (-β * ((p d.2) Q).val.excess)) := by
      unfold sosPeriodicLiftedWindowWeight
      apply Fintype.prod_equiv f
      intro P
      have h : (p d.2) (f P) = d.2 P := by
        simpa only [p, Equiv.piCongrLeft_symm_apply, Equiv.symm_apply_apply] using
          congrFun (p.symm_apply_apply d.2) P
      rw [h]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro Q _
      change ENNReal.ofReal (Real.exp (-β * ((p d.2) Q).val.excess)) =
        (sosOverlapGasActivity B φ hφ ⟨Q.val, (p d.2) Q⟩ : ENNReal)
      simp only [sosOverlapGasActivity, ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.exp_nonneg _)]
      rfl

/-- In the same chart, the actual restricted overlap gas has exactly the
same complete-list law as the planar kernel. The readout travels along the
explicit equivalence of complete histories and keeps every decoration. -/
theorem sosPhysicalRestrictedHistoryChart_kernel
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val |
      SosFinitePlanarHistory.faceTile q ∈ Ω},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hnLarge : 6 * (r + historyRadius β + 10) < (n : ℝ))
    (hβ : sosPlanarKernelThreshold ≤ β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) :
    let W := Ω.image (projectPeriodicTile n a b)
    let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb
    let lift := G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hnLarge
    let canon := sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower
      Ω hΩ ⟨planarHistory_reference φ hφ, hΩ⟩
    ((Overlap.TypeGas.lawPMF
      (sosOverlapRestrictedLaw B φ hφ hβ' (sosAllowedComponentTypes B φ hφ W))).map
      (fun X => sosPlanarWindowComponentList β Ω ⟨planarHistory_reference φ hφ, hΩ⟩ A
        (canon (lift.symm (E.symm X))))) =
      sosPlanarRestrictedKernel hβ n a b B Ω ⟨planarHistory_reference φ hφ, hΩ⟩ A := by
  dsimp only
  rw [← G.periodicRestrictedKernel_eq_planar φ hφ B Ω hΩ hbox center r hb hnLarge hβ A]
  unfold PlanarHistoryBoxCopyGeometry.periodicRestrictedKernel
    PlanarHistoryBoxCopyGeometry.periodicWindowPMF Overlap.TypeGas.lawPMF
  symm
  apply sosNormalizedMarkedLaw_eq_of_transport
    (sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb)
  · exact sosPhysicalRestrictedHistoryChart_weight B φ hφ Ω hΩ center r hn hb
  · intro X
    rw [Equiv.symm_apply_apply]

/-- At a fixed planar tile patch, the complete-list kernel is independent
of the periods and of the auxiliary coefficient scales. These inputs
establish finiteness of the same planar normalization. -/
theorem sosPhysicalRestrictedPlanarKernel_eq_of_commonPatch
    {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
    {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ+} (B₁ : SosEnlargedCoefficientScales n₁ a₁ b₁ β)
    (B₂ : SosEnlargedCoefficientScales n₂ a₂ b₂ β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling)
    (A : Finset HexVertex) :
    sosPlanarRestrictedKernel hβ n₁ a₁ b₁ B₁ Ω hΩ A =
      sosPlanarRestrictedKernel hβ n₂ a₂ b₂ B₂ Ω hΩ A := by
  rfl

/-- Copying a complete restricted component preserves both spin fields
at every cube in the embedded neighbor window, including the unchanged
boundary cubes. The two signed changes there therefore use the literal
intermediate and final spins of the actual periodic history. -/
theorem sosPhysicalChartComponent_spins
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val |
      SosFinitePlanarHistory.faceTile q ∈ Ω},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hnLarge : 6 * (r + historyRadius β + 10) < (n : ℝ))
    (p : SosPlanarContributingHistory (planarHistory_reference φ hφ) β Ω)
    (c : Cube) (hc : c ∈ G.neighborWindow) :
    let q := G.contributingEquiv φ hφ β B Ω hΩ hbox B.historyLength_gt_one B.radiusLower
      center r hb hnLarge p
    q.val.intermediate c = p.val.intermediate.val c ∧
    q.val.finalSurface c = p.val.finalState.val c := by
  let W := planarHistory_boxWindow L U
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  let d := planarHistory_localize φ W hφ
    (planarHistory_contributingBoxEquiv (planarHistory_reference φ hφ) β B.radiusLower Ω L U hbox p).val
  change (LocalCopy.copy π (sosSmallLocality_surfaceSpin φ) (W : Set Cube)
      d.intermediate).val (π c) = d.intermediate.val c ∧
    (LocalCopy.copy π (sosSmallLocality_surfaceSpin φ) (W : Set Cube)
      d.finalState).val (π c) = d.finalState.val c
  exact ⟨LocalCopy.copy_on_neighborhood π _ _ G.window_subset G.physical_injective _ hc,
    LocalCopy.copy_on_neighborhood π _ _ G.window_subset G.physical_injective _ hc⟩

/-- A copied history agrees with its planar fields on any common
injective chart containing its confinement window. -/
theorem sosBoxedPhysicalHistory_spins {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (p : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U))
    (T : Set Cube) (hWT : (↑(planarHistory_boxWindow L U) : Set Cube) ⊆ T)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b) T)
    (c : Cube) (hc : c ∈ T) :
    let q := (G.historyEquiv φ hφ p).val
    q.intermediate c = p.val.intermediate.val c ∧ q.finalSurface c = p.val.finalState.val c := by
  let W := planarHistory_boxWindow L U
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  let d := planarHistory_localize φ W hφ p
  change (LocalCopy.copy π (sosSmallLocality_surfaceSpin φ) (W : Set Cube)
      d.intermediate).val (π c) = d.intermediate.val c ∧
    (LocalCopy.copy π (sosSmallLocality_surfaceSpin φ) (W : Set Cube)
      d.finalState).val (π c) = d.finalState.val c
  exact ⟨LocalCopy.copy_on_neighborhood π _ _ hWT hinj _ hc,
    LocalCopy.copy_on_neighborhood π _ _ hWT hinj _ hc⟩

private theorem copiedStageChanges {X Y : Type*} (π : X → Y) (f : Y → Bool)
    (S : Set X) (hπ : Set.InjOn π S) (σ τ : LocalCopy.LiftedState π f S) :
    {y | (LocalCopy.copy π f S τ).val y ≠ (LocalCopy.copy π f S σ).val y} =
      π '' {x | τ.val x ≠ σ.val x} := by
  ext y
  constructor
  · intro hy
    have hmem : y ∈ π '' S := by
      by_contra h
      exact hy (((LocalCopy.copy π f S τ).property y h).trans
        ((LocalCopy.copy π f S σ).property y h).symm)
    obtain ⟨x, hx, rfl⟩ := hmem
    refine ⟨x, ?_, rfl⟩
    simpa only [Set.mem_setOf_eq, LocalCopy.copy_on_patch π f S hπ τ hx,
      LocalCopy.copy_on_patch π f S hπ σ hx] using hy
  · rintro ⟨x, hx, rfl⟩
    have hmem : x ∈ S := by
      by_contra h
      exact hx ((τ.property x h).trans (σ.property x h).symm)
    simpa only [Set.mem_setOf_eq, LocalCopy.copy_on_patch π f S hπ τ hmem,
      LocalCopy.copy_on_patch π f S hπ σ hmem] using hx

/-- The actual periodic changes of a component are precisely the
periodizations of the two planar change sets on its embedded sheet.
For the inner stage the reference is the copied intermediate, as in
the complete SOS marks. -/
theorem sosBoxedPhysicalHistory_stageChanges {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (p : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U))
    (c : Cube) :
    let q := (G.historyEquiv φ hφ p).val
    let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
    (q.intermediate c ≠ φ.val c ↔ π c ∈ π '' {x | p.val.intermediate.val x ≠ φ.val x}) ∧
    (q.finalSurface c ≠ q.intermediate c ↔
      π c ∈ π '' {x | p.val.finalState.val x ≠ p.val.intermediate.val x}) := by
  let W := planarHistory_boxWindow L U
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  let f := sosSmallLocality_surfaceSpin φ
  let d := planarHistory_localize φ W hφ p
  have hπ : Set.InjOn π (↑W : Set Cube) := G.physical_injective.mono G.window_subset
  have houter := LocalCopy.copy_disagreement_support π f (↑W : Set Cube) hπ d.intermediate
  have hinner := copiedStageChanges π f (↑W : Set Cube) hπ d.intermediate d.finalState
  exact ⟨Iff.of_eq (congrArg (fun S : Set (Cube ⧸ physicalLattice n a b) => π c ∈ S) houter),
    Iff.of_eq (congrArg (fun S : Set (Cube ⧸ physicalLattice n a b) => π c ∈ S) hinner)⟩

/-- An embedded horizontal section reads both complete stage changes on
the entire vertical query line. The bounds constrain only the horizontal
coordinates of the line and hence apply at every height. -/
theorem sosBoxedPhysicalHistory_columnChanges {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (p : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U))
    (z : Square) (k : ℤ)
    (hx : L 0 - 1 ≤ z.1 ∧ z.1 ≤ U 0 + 1)
    (hy : L 1 - 1 ≤ z.2 ∧ z.2 ≤ U 1 + 1)
    (hwx : U 0 - L 0 + 2 < (n : ℤ)) (hwy : U 1 - L 1 + 2 < (n : ℤ)) :
    let q := (G.historyEquiv φ hφ p).val
    let c : Cube := (z.1,z.2,k)
    (q.intermediate c ≠ φ.val c ↔ p.val.intermediate.val c ≠ φ.val c) ∧
    (q.finalSurface c ≠ q.intermediate c ↔ p.val.finalState.val c ≠ p.val.intermediate.val c) := by
  let c : Cube := (z.1,z.2,k)
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  have hsheet (x : Cube) (hw : x ∈ planarHistory_boxWindow L U) (he : π x = π c) : x = c := by
    have hbox := (planarHistory_mem_cubeBox (fun j => L j - 1) (fun j => U j + 1) x).mp hw
    have h0 : L 0 - 1 ≤ x.1 ∧ x.1 ≤ U 0 + 1 := hbox 0
    have h1 : L 1 - 1 ≤ x.2.1 ∧ x.2.1 ≤ U 1 + 1 := hbox 1
    have hn : 0 < (n : ℤ) := by exact_mod_cast n.pos
    obtain ⟨v,hv⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    have e₀ : v.1 * (n : ℤ) = x.1 - z.1 := congrArg Prod.fst hv
    have e₁ : v.2 * (n : ℤ) = x.2.1 - z.2 := congrArg (fun y : Cube => y.2.1) hv
    have hxz : x.1 - z.1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ⟨v.1, by rw [mul_comm, e₀]⟩ (by omega)
    have hyz : x.2.1 - z.2 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ⟨v.2, by rw [mul_comm, e₁]⟩ (by omega)
    have hv₀ : v.1 = 0 := (mul_eq_zero.mp (e₀.trans hxz)).resolve_right (ne_of_gt hn)
    have hv₁ : v.2 = 0 := (mul_eq_zero.mp (e₁.trans hyz)).resolve_right (ne_of_gt hn)
    have hz0 : x - c = 0 := by rw [← hv, show v = 0 from Prod.ext hv₀ hv₁, map_zero]
    exact sub_eq_zero.mp hz0
  have hset (S : Set Cube) (hS : S ⊆ (↑(planarHistory_boxWindow L U) : Set Cube)) :
      π c ∈ π '' S ↔ c ∈ S :=
    ⟨fun ⟨x,hx,he⟩ => hsheet x (hS hx) he ▸ hx, fun hc => ⟨c,hc,rfl⟩⟩
  obtain ⟨ho,hi⟩ := sosBoxedPhysicalHistory_stageChanges φ hφ G p c
  refine ⟨ho.trans (hset _ ?_), hi.trans (hset _ ?_)⟩
  · intro x hne
    by_contra hx
    exact hne (p.val.outside_modificationWindow x (fun hm => hx (p.property hm))).1
  · intro x hne
    by_contra hx
    obtain ⟨hc₁,hc₂,_⟩ := p.val.outside_modificationWindow x (fun hm => hx (p.property hm))
    exact hne (hc₂.trans hc₁.symm)

/-- A complete component copied from two possibly different boxes has
the same planar history whenever both boxes sit in one embedded chart.
This includes both entire unordered defect families, not only the two
projected configurations. -/
theorem sosBoxedPhysicalHistory_eq_of_sameCopy {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    {L U L₁ U₁ L₂ U₂ : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (G₁ : PlanarHistoryBoxCopyGeometry n a b L₁ U₁)
    (G₂ : PlanarHistoryBoxCopyGeometry n a b L₂ U₂)
    (h₁ : planarHistory_boxWindow L₁ U₁ ⊆ planarHistory_boxWindow L U)
    (h₂ : planarHistory_boxWindow L₂ U₂ ⊆ planarHistory_boxWindow L U)
    (p₁ : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L₁ U₁))
    (p₂ : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L₂ U₂))
    (hp : (G₁.historyEquiv φ hφ p₁).val = (G₂.historyEquiv φ hφ p₂).val) :
    p₁.val = p₂.val := by
  let W := planarHistory_boxWindow L U
  let P₁ : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W :=
    ⟨p₁.val,p₁.property.trans h₁⟩
  let P₂ : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W :=
    ⟨p₂.val,p₂.property.trans h₂⟩
  have hfield (c : Cube) :
      p₁.val.intermediate.val c = p₂.val.intermediate.val c ∧
        p₁.val.finalState.val c = p₂.val.finalState.val c := by
    by_cases hc : c ∈ W
    · have h₁' := sosBoxedPhysicalHistory_spins φ hφ G₁ p₁ G.neighborWindow
        (fun _ h => G.window_subset (h₁ h)) G.physical_injective c (G.window_subset hc)
      have h₂' := sosBoxedPhysicalHistory_spins φ hφ G₂ p₂ G.neighborWindow
        (fun _ h => G.window_subset (h₂ h)) G.physical_injective c (G.window_subset hc)
      rw [hp] at h₁'
      exact ⟨h₁'.1.symm.trans h₂'.1, h₁'.2.symm.trans h₂'.2⟩
    · have ha := p₁.val.outside_modificationWindow c (fun hm => hc (P₁.property hm))
      have hb := p₂.val.outside_modificationWindow c (fun hm => hc (P₂.property hm))
      exact ⟨ha.1.trans hb.1.symm, ha.2.1.trans hb.2.1.symm⟩
  have h : P₁ = P₂ := by
    apply (planarHistory_windowEquiv φ W hφ).injective
    apply sosSmallLocality_planarHistory_eq_of_states φ hφ (W : Set Cube)
      G.neighborWindow W.finite_toSet G.window_subset G.physical_injective G.neighbors
      G.sheets G.window_sheet G.star_sheet G.sheet_injective
    · apply Subtype.ext
      exact funext fun c => (hfield c).1
    · apply Subtype.ext
      exact funext fun c => (hfield c).2
  exact congrArg Subtype.val h

end
end TiltedIsing.Impl.Transfer
end
