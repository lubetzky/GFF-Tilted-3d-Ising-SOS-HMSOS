-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeForestTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeImageMixed
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionResidualTaylor

/-! # Joint ordinary and compensator coefficients on the native forest sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The mixed coefficient on the original finite image and history
windows. The ordinary multidegree selects the whole labelled primitive
tuple, and one compensator coefficient covers the complete tested
forest row. The original colour and image filters act before either
coefficient is taken. -/
theorem UVQuotientCutoff.taggedNativeImagePolynomial_mixedCoeff_eq_forestJets
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    {ι : Type*} [DecidableEq ι] (tag : TorusFirstTreesInput T J[T,E] → ι)
    (W : UVJointImageWindow E images) (v : QuotientWord T) (α : Option ι →₀ ℕ) (n : ℕ) :
    let read (k : ↥F.orders) (h : UVNativeWordHistory F k v.1) :=
      ∑ a ∈ (W k.val h.val v).filter (fun a =>
        ∀ i, (out (a i).1).2 = decide (((uvEmittingLabel h.val) i).2 = 0)),
        F.taggedNativeImageRowJet D β ξ hT G S O cut r out o v k h a n
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n
      (fun z => (F.taggedNativeImagePolynomial D β ξ hT G S O cut r out o tag W v z).coeff α) 0 =
      ∑ k : ↥F.orders, ∑ a : UVNativeForestSection F k v.1,
        if physicalT3ChildTagCount (some ∘ tag ∘ a.1.val) = α then
          ∑ s : UVNativeForestSectionHistories a, (read k (a.history s)).coeff n
        else 0 := by
  intro read
  let hist (z : ℂ) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1) :=
    F.taggedNativeImageHistory D β ξ hT G S O cut r out o W v k h z
  have hhist (k : ↥F.orders) (h : UVNativeWordHistory F k v.1) :
      AgreesThrough (fun z => hist z k h) (read k h) n := by
    unfold hist UVQuotientCutoff.taggedNativeImageHistory read
    exact agreesThrough_sum _ _ _ fun b _ =>
      F.taggedNativeImageRow_taylor D β ξ hT G S O hO hM cut r out o v k h b n
  let P := ∑ k : ↥F.orders, ∑ a : UVNativeForestSection F k v.1,
    if physicalT3ChildTagCount (some ∘ tag ∘ a.1.val) = α then
      ∑ s : UVNativeForestSectionHistories a, read k (a.history s) else 0
  have hP : AgreesThrough (fun z => ∑ k : ↥F.orders, ∑ a : UVNativeForestSection F k v.1,
        if physicalT3ChildTagCount (some ∘ tag ∘ a.1.val) = α then
          ∑ s : UVNativeForestSectionHistories a, hist z k (a.history s) else 0) P n := by
    unfold P
    refine agreesThrough_sum _ _ _ fun k _ => agreesThrough_sum _ _ _ fun a _ => ?_
    by_cases ha : physicalT3ChildTagCount (some ∘ tag ∘ a.1.val) = α
    · simp only [ha, ite_true]
      exact agreesThrough_sum _ _ _ fun s _ => hhist k (a.history s)
    · simpa only [ha, ite_false, map_zero] using agreesThrough_const (0 : ℂ) n
  rw [F.taggedNativeImagePolynomial_mixedCoeff_eq_forestSections D β ξ hT G S O cut r out o
    tag W v α n, hP.2 n le_rfl, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul]
  simp only [P, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
