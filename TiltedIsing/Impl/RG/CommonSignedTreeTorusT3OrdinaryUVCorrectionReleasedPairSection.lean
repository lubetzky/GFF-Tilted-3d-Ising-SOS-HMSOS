-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedPairs
import Mathlib.Tactic

/-! # Signed lower-section differences on the original released UV patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvTaggedReleasedPairing_eq_flavourSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (k : ℕ) (x y : Q[T]) :
    uvTaggedReleasedPairing G S O k x y =
      ∑ w : Fin 2, ∑ u : Fin G.modes,
        finiteVolumeBBFGridBlack Γ[T] (G.flavorTwist O)
          (w, JetMultiIndex.zero, x) (G.grid u) *
        (physicalTorusUVIntegratedDiagonal G O 0 u * uvTaggedLinkPower G S O k u) *
        finiteVolumeBBFGridWhite Γ[T] (G.flavorTwist O)
          (w, JetMultiIndex.zero, y) (G.grid u) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  symm
  apply Finset.sum_eq_single (G.grid u).1
  · intro w _ hw
    simp [finiteVolumeBBFGridBlack, hw]
  · simp

/-- At fixed released patch sites, the compensated lower pairing has
its finite plane term, the nonprincipal torus images and the signed plane
first exits. The flavour-dependent quotient gauge multiplies each of
the three terms. -/
theorem uvTaggedReleasedPairing_eq_section_add_images_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (k : ℕ) (x y : V) :
    let τ := G.flavorTwist O
    let P := sourceFastSetup S.family S.member
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let M := physicalT3NeumannInsertion C J true
    let A := physicalT3UVPlaneInsertion P O true
    let I w := ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x)
    let L w := ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), y)
    let loc := physicalT3CorrectionSectionCoord ix
    let Δ := x.val - y.val
    let f w (z : Pt) := physicalT3PlanePowers A
      (fun a => g.value a ((jetWhiteLabel w, JetMultiIndex.zero), 0))
      k ((jetBlackLabel w, JetMultiIndex.zero), z)
    let exit w t := physicalT3UVSectionExit P O ix true
      (physicalT3PlanePowers A (fun a => g.value a (loc (L w))) t)
    uvTaggedReleasedPairing G S O k (x.val : Q[T]) (y.val : Q[T]) =
      ∑ w : Fin 2, τ w Δ * ((C * (-(J.transpose * C)) ^ k) (I w) (L w) +
        firstStepImageRemainder Γ[T] ((τ w).compAddMonoidHom Γ[T].subtype) (f w) Δ +
        ∑ t : Fin k, (((M ^ t.val) *ᵥ exit w (k - (t.val + 1))) (I w))) := by
  intro τ P g C J M A I L loc Δ f exit
  rw [uvTaggedReleasedPairing_eq_flavourSum]
  apply Finset.sum_congr rfl
  intro w _
  have hs := physicalT3_uvNativeCovariancePower_sub_section_eq_images_add_exits
    G S O hO hR hC ix k w JetMultiIndex.zero JetMultiIndex.zero x y
  dsimp only at hs
  have hτ : τ w Δ ≠ 0 := ((τ w).val_isUnit _).ne_zero
  apply (mul_left_cancel₀ (inv_ne_zero hτ))
  rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul]
  exact (sub_eq_iff_eq_add.mp hs).trans (by ac_rfl)

/-- The lower section expansion at the original two lifted patch addresses.
The site representatives are exactly the physical mode coordinates of
the released patches. The two outgoing images remain independent. -/
theorem uvTaggedReleasedPairRow_eq_section_add_images_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    (i j : Fin (Fintype.card X[T])) (k : ℕ) (p : UVTaggedReleasedPairAddress T d)
    (hp : (out p.1.1).2 = false ∧ (out p.2.1).2 = true)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hx : torusFirstStepModeCoordinates (o (out p.1.1).1) ∈ V)
    (hy : torusFirstStepModeCoordinates (o (out p.2.1).1) ∈ V) :
    let a := o (out p.1.1).1
    let b := o (out p.2.1).1
    let x : V := ⟨torusFirstStepModeCoordinates a, hx⟩
    let y : V := ⟨torusFirstStepModeCoordinates b, hy⟩
    let B := physicalT3OuterSiteLine cut G.twist r 1 (o (rgBerezinCoordinateIndex T i)) a p.1.2
    let W := physicalT3OuterSiteLine cut G.twist r 0 (o (rgBerezinCoordinateIndex T j)) b p.2.2
    let τ := G.flavorTwist O
    let P := sourceFastSetup S.family S.member
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let M := physicalT3NeumannInsertion C J true
    let A := physicalT3UVPlaneInsertion P O true
    let I w := ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x)
    let L w := ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), y)
    let loc := physicalT3CorrectionSectionCoord ix
    let Δ := x.val - y.val
    let f w (z : Pt) := physicalT3PlanePowers A
      (fun l => g.value l ((jetWhiteLabel w, JetMultiIndex.zero), 0))
      k ((jetBlackLabel w, JetMultiIndex.zero), z)
    let exit w t := physicalT3UVSectionExit P O ix true
      (physicalT3PlanePowers A (fun l => g.value l (loc (L w))) t)
    uvTaggedReleasedPairRow G S O cut r out o i j k p =
      B * (∑ w : Fin 2, τ w Δ * ((C * (-(J.transpose * C)) ^ k) (I w) (L w) +
        firstStepImageRemainder Γ[T] ((τ w).compAddMonoidHom Γ[T].subtype) (f w) Δ +
        ∑ t : Fin k, (((M ^ t.val) *ᵥ exit w (k - (t.val + 1))) (I w)))) * W := by
  intro a b x y B W τ P g C J M A I L loc Δ f exit
  let q := torusFirstStepModeQuotientEquiv T
  have ha : q (out p.1.1).1 = (x.val : Q[T]) := by
    exact (congrArg q (ho (out p.1.1).1)).symm.trans (torusFirstStepModeQuotientEquiv_mk T a)
  have hb : q (out p.2.1).1 = (y.val : Q[T]) := by
    exact (congrArg q (ho (out p.2.1).1)).symm.trans (torusFirstStepModeQuotientEquiv_mk T b)
  have hrow : uvTaggedReleasedPairRow G S O cut r out o i j k p =
      B * uvTaggedReleasedPairing G S O k (x.val : Q[T]) (y.val : Q[T]) * W := by
    unfold uvTaggedReleasedPairRow
    rw [ite_eq_left hp]
    change B * uvTaggedReleasedPairing G S O k (q (out p.1.1).1) (q (out p.2.1).1) * W = _
    rw [ha, hb]
  rw [hrow]
  exact congrArg (fun z => B * z * W)
    (uvTaggedReleasedPairing_eq_section_add_images_add_exits G S O hO hR hC ix k x y)

/-- At fixed original fast sites and an arbitrary pair-image mask, the
native coefficient splits into the retained signed patch rows and the
omitted signed rows. The bare fast entry occurs once and only at order
zero. The omitted rows include masked principal images. -/
theorem uvTaggedNativeCovarianceJet_coeff_eq_retained_add_omitted
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    (i j : Fin (Fintype.card X[T])) {n k : ℕ} (hk : k ≤ n)
    (F : Finset (UVTaggedReleasedPairAddress T d)) :
    let base := if k = 0 then witnessMovingPhysicalSiteCovariance
      T S.family S.member G.twist i j else 0
    let row := uvTaggedReleasedPairRow G S O cut r out o i j k
    (uvTaggedNativeCovarianceJet G S O cut r out n i j).coeff k =
      base + ((∑ a ∈ F, row a) + ∑' a : {a // a ∉ F}, row a.val) := by
  intro base row
  have h := (uvTaggedNativeCovarianceJet_coeff_eq_releasedPairs G S O cut r out o ho i j hk).1
  exact (eq_add_of_sub_eq (h.tsum_eq.symm.trans
    (h.summable.sum_add_tsum_subtype_compl F).symm)).trans (add_comm _ _)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
