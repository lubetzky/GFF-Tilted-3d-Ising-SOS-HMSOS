-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildJetMass
import Mathlib.Tactic

/-! # Literal child words of the independently retained primitive window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- The original primitive window restricted to one positive degree.
Balanced choices, selected trees and residual histories keep their
production addresses. Only the outgoing labels are supplied separately. -/
abbrev UVPlaneChildDegreeWindow (inputs : Finset TorusFirstTreesPlanarInput)
    (orders : Finset ℕ) (m : ℕ) :=
  Σ r : orders, Σ P : Fin (r.val+1) → ↥inputs,
    {h : UVPlaneFastTupleHistory (Subtype.val ∘ P) // h.degree = m}

private def childHistory {inputs : Finset TorusFirstTreesPlanarInput} {orders : Finset ℕ}
    {m : ℕ} (hm : 0 < m) (i : UVPlaneChildDegreeWindow inputs orders m) : UVPlanePositiveFastHistory :=
  ⟨i.1.val, Subtype.val ∘ i.2.1, ⟨i.2.2.val, lt_of_lt_of_eq hm i.2.2.property.symm⟩⟩

private theorem childHistory_injective {inputs : Finset TorusFirstTreesPlanarInput} {orders : Finset ℕ}
    {m : ℕ} (hm : 0 < m) :
    Function.Injective (childHistory (inputs := inputs) (orders := orders) hm) := by
  rintro ⟨r,P,h⟩ ⟨r',P',h'⟩ he
  have hr : r = r' := Subtype.ext (congrArg Sigma.fst he)
  subst r'
  have he₁ := eq_of_heq (Sigma.mk.inj he).2
  have hP : P = P' := funext fun j => Subtype.ext (congrFun (congrArg Sigma.fst he₁) j)
  subst P'
  have he₂ := eq_of_heq (Sigma.mk.inj he₁).2
  have hv := congrArg
    (fun j : {j : UVPlaneFastTupleHistory (Subtype.val ∘ P) // 0 < j.degree} => j.val) he₂
  have hh : h = h' := Subtype.ext hv
  subst h'
  rfl

/-- The weighted sum on the literal correction child word, at any
prescribed pivot, is bounded by the complete bare-history cap at the
doubled field radius. The factorial is the length factorial of this
same raw word. The compensating insertion has its own address in
`physicalT3PlaneOuterRawRows`. -/
theorem physicalT3_uvPlaneChild_literalMass_le_of_allMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d m : ℕ} (hm : 0 < m) (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (pivot : Fin m) (pin : Pt) (p : Fin 2 → ℝ × ℝ)
    {t : ℝ} (ht : 0 ≤ t) (κ s c : ℝ) (cap : ℝ≥0∞) :
    let b := max ‖u‖ ‖u⁻¹‖
    (∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) *
        h.assignedMass D β ξ weights fast emit (2*(t*b)) κ s pin root x) ≤ cap →
    let I := UVPlaneChildDegreeWindow inputs orders m
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs
    let amp (i : I) (f : Fin i.2.2.val.degree → Fin (2*d))
        (U : Finset (Fin (2*d))) (α : Fin m → Fin 4) (x : Fin m → Pt) :=
      let v := initialEndpoint_originalTuple α (fun j => -x j)
      let h := i.2.2.val
      if Finset.univ.image v = U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) then
        (initialEndpoint_orderingSign v * infraredFermiPhase p α x) *
          ((R i.1.val [] U).amplitude ⟨i.2.1, Fin.elim0, h.1, h.2.1, h.2.2, f⟩ *
            initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U))
      else 0
    let jetAmp (i : I) (f : Fin i.2.2.val.degree → Fin (2*d)) (U : Finset (Fin (2*d)))
        (a : Fin m → JetLeg) (x : Fin m → Pt) :=
      if ∀ j, (a j).2 = JetMultiIndex.zero then amp i f U (Prod.fst ∘ a) x else 0
    (∑' i : I, ∑ f, ∑ U,
      let h := i.2.2.val
      let y j := torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (f j)).2
      ENNReal.ofReal (t^m) *
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.outgoingLength y))) *
        ∑' v : {v : Fin m → JetLeg × Pt // (v pivot).2 = pin},
          ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val)) *
            ENNReal.ofReal (jetPositionWeight κ s (Prod.snd ∘ v.val)) *
              ‖jetAmp i f U (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ) ≤
      (m.factorial : ℝ≥0∞) * cap := by
  intro b hcap I R amp jetAmp
  let H := childHistory (inputs := inputs) (orders := orders) hm
  refine uvPlaneChild_degreeMass_le_of_allMarks D β ξ weights fast emit ht
    (le_max_of_le_left (norm_nonneg u)) κ s c pin m H (childHistory_injective hm)
    (fun i => i.2.2.property) _ cap ?_ hcap
  rintro ⟨r,P,h,hd⟩
  have hh : 0 < h.degree := hd ▸ hm
  have hbase := physicalT3_uvPlaneChild_historyMass_le_of_siteReadout D β ξ weights (d := d)
    fast emit site loc sites u inputs hsite P h hh pivot pin p ht κ s c
  refine le_trans ?_ hbase
  apply Finset.sum_le_sum
  intro f _
  apply Finset.sum_le_sum
  intro U _
  rw [uvPlaneChild_pinnedJetMass_eq_zeroJet pivot pin κ s (amp ⟨r,P,h,hd⟩ f U)]
  simp only [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro α
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x pivot = pin
  · simp only [amp, hx, true_and, ite_true, hd, mul_assoc]
    exact le_rfl
  · simp only [hx, ite_false, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Packet3
