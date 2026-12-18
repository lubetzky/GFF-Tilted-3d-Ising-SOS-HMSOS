-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffMassGeom
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumNotKeptLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneFastAddressRestrict
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOriginalPlaneChildMass
import Mathlib.Tactic

/-! # The weighted mass of the telescoped difference of two original-plane colour contractions

The children are the original fast addresses over a finite set `A` of planar inputs, restricted to a
window `V` of positions, and the two contractions differ by the addresses having a primitive
outside a subset `Zs ⊆ A`. The slot caps of `uvPlaneDatum_diffMass_le_of_geom` are discharged by
`physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks` and the geometric hypothesis
by `uvPlaneDatum_length_ge_of_far` and `uvPlaneDatum_length_ge_of_oversize`. The only remaining
hypothesis is `hnk`, a plane-world form of the property `UVSectionNotKeptFarOrOversize` of the
owner ball: an input of `A` outside `Zs` and of nonzero amplitude has a support vertex at
distance at least `ρ + 6 R` from the centre `c₀`, or at least `N` edges. The result holds at every
external count `d.external`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- A nonzero fast address has nonzero amplitude at every primitive of its tuple. -/
theorem uvPlaneFastRawAddress_inr_amp_ne_zero
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt)
    (k : O) (I : Finset (Fin (2 * d))) (P : Fin (k.val + 1) → A)
    (hh : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
    (hw : UVPlaneFastRawAddress.weight C loc emit amp sites J w m α x
      (Sum.inr ⟨k, I, P, hh⟩ : UVPlaneFastRawAddress A O d) ≠ 0) (v : Fin (k.val + 1)) :
    amp (P v).val ≠ 0 := by
  simp only [UVPlaneFastRawAddress.weight] at hw
  split_ifs at hw with h1 h2
  swap
  · exact absurd rfl hw
  swap
  · exact absurd rfl hw
  have hW := right_ne_zero_of_mul (right_ne_zero_of_mul hw)
  unfold physicalT3PlaneFastHistoryWeight at hW
  have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul hW)
  exact Finset.prod_ne_zero_iff.mp h3 v (Finset.mem_univ v)

/-- The window-restricted original fast row at the empty word. -/
@[expose] noncomputable def uvPlaneOriginalRow
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (p : Fin 2 → ℝ × ℝ) (y : PhysicalChartParameter) (s : ℝ) (V : Finset Pt)
    (j : UVPlaneFastRawAddress A O b) (m : ℕ) (a : Fin m → JetLeg) (x : Fin m → Pt) : ℂ :=
  if ∀ i, x i ∈ V then
    j.weight (fun i j => fast (site i - site j)) loc (uvUnaryPlaneWindowEmit site sites u emit)
      (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) (uvPlaneSupportSites sites)
      (JetKernel.localize p s (coefficientRgCompensatingJet y)) [] m a x
  else 0

theorem uvPlaneSlotMaskedRow_enorm_le {r : ℕ} {H : Type*} (good : H → Prop)
    (rowV : H → (m : ℕ) → (Fin m → JetLeg) → (Fin m → Pt) → ℂ) (l i : Fin (r+1)) (j : H)
    (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) :
    ‖uvPlaneSlotMaskedRow good rowV l i j m α x‖ₑ ≤ ‖rowV j m α x‖ₑ := by
  unfold uvPlaneSlotMaskedRow
  split_ifs <;> simp

/-- **The weighted mass of the telescoped difference of the original-plane colour contractions.**
At every external count `d.external`: the children are the window-restricted original fast
addresses over `A`; `Ka` keeps the addresses all of whose primitives lie in `Zs` and `Kb` keeps all
of them (`hKa`, `hKb`). Under `hnk` (the far-or-oversize dichotomy of the inputs of `A` outside
`Zs`) the weighted pinned sum of `‖TC_b - TC_a‖` carries the factor
`exp (-c sqrt (s min (R, N - 1)))`. -/
theorem uvPlaneDatum_diffMass_le_of_notKept
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b r : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree,
      ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (d : JetKernelOneStepColorDatum (r+1)) (V : Finset Pt) (k : ℕ)
    (Zs : Finset TorusFirstTreesPlanarInput)
    (hord : ∀ j : UVPlaneFastRawAddress A O b, uvPlaneFastAddressOrder j ≤ k)
    (Ka Kb : ℕ → SourceRGRawKernel)
    (hKa : ∀ z ≤ k, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Ka z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z ∧
          uvPlaneFastAddressInPatterns Zs j then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    (hKb : ∀ z ≤ k, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Kb z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    (pin : Fin d.external) (x₀ c₀ : Pt) (ρ R N : ℝ)
    (hρ : firstIntegrationLatticeLength (x₀ - c₀) ≤ ρ)
    (hnk : ∀ P ∈ A, P ∉ Zs → vacuumPlanarAllocatedAmplitude D β ξ weights P [] ≠ 0 →
      (∃ a ∈ P.support,
        ρ + 6 * R ≤ firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - c₀)) ∨
        N ≤ (P.edges.card : ℝ)) :
    (∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = x₀},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
        jetPositionWeight κ s (Prod.snd ∘ y.val)) *
        ‖physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) -
          physicalT3NativeUVPlanarTaggedColor g d
            (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) k d.external
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * min R (N - 1)))) *
      (((r+1).factorial : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin d.external),
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          ∑ l : Fin (r+1),
            ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((d.family.words i).length.factorial : ℝ))⁻¹) *
              (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
                ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r *
                ∏ i, ((((d.family.words i).length.factorial : ℝ≥0∞) * cap +
                  (if (d.family.words i).length = 2 then ENNReal.ofReal (t^2) *
                    ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)) else 0)) /
                  ENNReal.ofReal (t^((d.family.words i).length))))) := by
  classical
  have hs : 0 < s := G.scale_pos
  set rowV := uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V
    (b := b) with hrowV
  set l₀ := coefficientRgCompensatingJet y with hl₀
  -- the caps
  have hChild : ∀ l i (j : Fin (d.family.words i).length) (t' : Pt),
      (∑' v : {v : Fin (d.family.words i).length → JetLeg × Pt // (v j).2 = t'},
        ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
          jetPositionWeight κ s (Prod.snd ∘ v.val)) *
          (uvPlaneSlotRows (uvPlaneFastAddressInPatterns Zs) rowV l i (d.family.words i).length
            v.val).reservedMass (UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)) s c) ≤
        (((d.family.words i).length.factorial : ℝ≥0∞) * cap +
          (if (d.family.words i).length = 2 then ENNReal.ofReal (t^2) *
            ENNReal.ofReal (14*s*(l₀.magnitude : ℝ)) else 0)) /
          ENNReal.ofReal (t^((d.family.words i).length)) := by
    intro l i j t'
    have hm : 0 < (d.family.words i).length := by
      rw [d.length]
      omega
    have hchild := physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks
      D β ξ weights (d := b) (p := p) hm fast emit site loc sites u A O hsite j t' y ht κ s c
      hs cap (hCap t') (fun v _ => ∀ k, (v k).2 ∈ V)
    simp only at hchild
    refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) hchild
    refine mul_le_mul' le_rfl ?_
    unfold PhysicalT3PlaneRows.reservedMass
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hv : ∀ k, (v.val k).2 ∈ V
    · rw [ite_eq_left hv]
      refine mul_le_mul' le_rfl ?_
      refine le_trans (uvPlaneSlotMaskedRow_enorm_le _ _ _ _ _ _ _ _) ?_
      simp only [rowV, uvPlaneOriginalRow, Function.comp_apply]
      rw [ite_eq_left (show ∀ k : Fin (d.family.words i).length, (v.val k).2 ∈ V from hv)]
    · rw [ite_eq_right hv]
      have h0 : rowV a (d.family.words i).length (Prod.fst ∘ v.val) (Prod.snd ∘ v.val) = 0 := by
        simp only [rowV, uvPlaneOriginalRow, Function.comp_apply]
        rw [ite_eq_right (show ¬ ∀ k : Fin (d.family.words i).length, (v.val k).2 ∈ V from hv)]
      have := uvPlaneSlotMaskedRow_enorm_le (uvPlaneFastAddressInPatterns Zs) rowV l i a
        (d.family.words i).length (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)
      rw [h0] at this
      simp only [enorm_zero, nonpos_iff_eq_zero] at this
      change _ * ‖uvPlaneSlotMaskedRow (uvPlaneFastAddressInPatterns Zs) rowV l i a
        (d.family.words i).length (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ ≤ _
      rw [this]
      simp
  have hL : ∀ j : UVPlaneFastRawAddress A O b,
      0 ≤ UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) j :=
    fun j => UVPlaneFastRawAddress.length_nonneg _ j
  refine uvPlaneDatum_diffMass_le_of_geom g G hκ hc d V k uvPlaneFastAddressOrder hord
    (uvPlaneFastAddressInPatterns Zs) rowV Ka Kb hKa hKb
    (UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)) hL pin x₀
    (fun i => (((d.family.words i).length.factorial : ℝ≥0∞) * cap +
      (if (d.family.words i).length = 2 then ENNReal.ofReal (t^2) *
        ENNReal.ofReal (14*s*(l₀.magnitude : ℝ)) else 0)) /
      ENNReal.ofReal (t^((d.family.words i).length))) hChild (min R (N - 1)) ?_
  intro yv hy σ uu h l j hbad hrow
  have hrowW : ∀ i, (j i).weight (fun i j => fast (site i - site j)) loc
      (uvUnaryPlaneWindowEmit site sites u emit)
      (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) (uvPlaneSupportSites sites)
      (JetKernel.localize p s l₀) [] (d.family.words i).length
      (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ yv) (Prod.snd ∘ yv)
        (⟨Fin.elim0, σ, uu, h⟩ : PhysicalT3ProductionVertex d.family []
          (uvPlaneInternalWords d.pairs V)) i)
      (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ yv) (Prod.snd ∘ yv)
        (⟨Fin.elim0, σ, uu, h⟩ : PhysicalT3ProductionVertex d.family []
          (uvPlaneInternalWords d.pairs V)) i) ≠ 0 := by
    intro i hz
    apply hrow i
    simp only [rowV, uvPlaneOriginalRow]
    split_ifs
    · exact hz
    · rfl
  rcases hjl : j l with u' | ⟨k', I', P', hh'⟩
  · rw [hjl] at hbad
    exact absurd trivial hbad
  · rw [hjl] at hbad
    simp only [uvPlaneFastAddressInPatterns, not_forall] at hbad
    obtain ⟨v, hv⟩ := hbad
    have hwl := hrowW l
    rw [hjl] at hwl
    have hamp := uvPlaneFastRawAddress_inr_amp_ne_zero _ _ _ _ _ _ _ _ _ _ k' I' P' hh' hwl v
    rcases hnk (P' v).val (P' v).property hv hamp with ⟨a, ha, hfar⟩ | hover
    · have hlen := uvPlaneDatum_length_ge_of_far (fun i j => fast (site i - site j)) loc
        (uvUnaryPlaneWindowEmit site sites u emit)
        (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) sites
        (JetKernel.localize p s l₀) s l₀ rfl d V σ uu h yv j hrowW pin l hjl ha c₀
        (by rw [hy]; exact hρ) hfar
      exact (min_le_left _ _).trans hlen
    · have hOver : (j l).Oversize N := by
        rw [hjl]
        exact ⟨v, hover⟩
      have hlen := uvPlaneDatum_length_ge_of_oversize sites d V σ uu h j l hOver
      exact (min_le_right _ _).trans hlen

end TiltedIsing.Impl.RG.Packet3
