-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedPairSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeForestCoefficients
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFastImages

/-! # Physical section and signed complements of a native covariance jet -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The section coefficient and the signed image and exit coefficients of
one released pair. The two patch factors stay attached to their original
fast slots. A retained address must have both lifted positions in the section. -/
@[expose] noncomputable def uvTaggedLiftedPairTerms
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) (i j : Fin (Fintype.card X[T])) (k : ℕ)
    (p : UVTaggedReleasedPairAddress T d)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) : ℂ × ℂ :=
  let o := physicalT3UVMatchedSiteLift T root
  let z := p.liftedPositions out o
  if h : (out p.1.1).2 = false ∧ (out p.2.1).2 = true ∧ z.1 ∈ V ∧ z.2 ∈ V then
    let R := torusFirstStepModeCoordinates
    let x : V := ⟨z.1, h.2.2.1⟩
    let y : V := ⟨z.2, h.2.2.2⟩
    let B := physicalT3OuterSiteLine cut G.twist r 1
      (o (rgBerezinCoordinateIndex T i)) (R.symm x.val) (0 : Γ[T])
    let W := physicalT3OuterSiteLine cut G.twist r 0
      (o (rgBerezinCoordinateIndex T j)) (R.symm y.val) (0 : Γ[T])
    let τ := G.flavorTwist O
    let P := sourceFastSetup S.family S.member
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let A := physicalT3UVPlaneInsertion P O true
    let K := physicalT3NeumannInsertion C J true
    let I w := ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x)
    let L w := ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), y)
    let loc := physicalT3CorrectionSectionCoord ix
    let Δ := x.val - y.val
    let f w (v : Pt) := physicalT3PlanePowers A
      (fun a => g.value a ((jetWhiteLabel w, JetMultiIndex.zero), 0))
      k ((jetBlackLabel w, JetMultiIndex.zero), v)
    let exit w t := physicalT3UVSectionExit P O ix true
      (physicalT3PlanePowers A (fun a => g.value a (loc (L w))) t)
    (B * (∑ w : Fin 2, τ w Δ * (C * (-(J.transpose * C)) ^ k) (I w) (L w)) * W,
     B * (∑ w : Fin 2, τ w Δ *
       (firstStepImageRemainder Γ[T] ((τ w).compAddMonoidHom Γ[T].subtype) (f w) Δ +
         ∑ t : Fin k, (((K ^ t.val) *ᵥ exit w (k - (t.val + 1))) (I w)))) * W)
  else (0, 0)

private theorem releasedPair_eq_liftedPairTerms
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) (i j : Fin (Fintype.card X[T])) (k : ℕ)
    (p : UVTaggedReleasedPairAddress T d)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hx : (p.liftedPositions out (physicalT3UVMatchedSiteLift T root)).1 ∈ V)
    (hy : (p.liftedPositions out (physicalT3UVMatchedSiteLift T root)).2 ∈ V) :
    let terms := uvTaggedLiftedPairTerms G S O cut r out root i j k p ix
    uvTaggedReleasedPairRow G S O cut r out (physicalT3UVMatchedSiteLift T root) i j k p =
      terms.1 + terms.2 := by
  intro terms
  by_cases hb : (out p.1.1).2 = false ∧ (out p.2.1).2 = true
  · have hh := uvTaggedReleasedPairRow_eq_liftedSection_add_images_add_exits
      G S O hO hM hC cut r out root i j k p hb ix hx hy
    have hmem : (out p.1.1).2 = false ∧ (out p.2.1).2 = true ∧
        (p.liftedPositions out (physicalT3UVMatchedSiteLift T root)).1 ∈ V ∧
        (p.liftedPositions out (physicalT3UVMatchedSiteLift T root)).2 ∈ V :=
      ⟨hb.1, hb.2, hx, hy⟩
    simp only [terms, uvTaggedLiftedPairTerms, dite_eq_left hmem]
    dsimp only at hh ⊢
    rw [hh]
    simp only [add_assoc, mul_add, Finset.sum_add_distrib, add_mul]
  · have hn : ¬ ((out p.1.1).2 = false ∧ (out p.2.1).2 = true ∧
      (p.liftedPositions out (physicalT3UVMatchedSiteLift T root)).1 ∈ V ∧
      (p.liftedPositions out (physicalT3UVMatchedSiteLift T root)).2 ∈ V) :=
      fun h => hb ⟨h.1, h.2.1⟩
    simp only [terms, uvTaggedLiftedPairTerms, dite_eq_right hn, uvTaggedReleasedPairRow, ite_eq_right hb,
      add_zero]

/-- At one fixed physical root, every coefficient of the native entry
uses the zero-period fast line and the retained section pairs. The other
terms are the signed fast images, the retained lower images and first
exits, and the native pair complement. A short image removed by the
original mask or by the plane spatial section still occurs in that
complement. This applies to either a selected or residual entry. -/
theorem uvTaggedNativeCovarianceJet_coeff_eq_liftedWindow_add_complements
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) (i j : Fin (Fintype.card X[T])) {n k : ℕ} (hk : k ≤ n)
    (F : Finset (UVTaggedReleasedPairAddress T d))
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let o := physicalT3UVMatchedSiteLift T root
    let fast := physicalTorusOuterFastImage S (o (rgBerezinCoordinateIndex T i))
      (o (rgBerezinCoordinateIndex T j))
    let retained := F.filter (fun p =>
      (p.liftedPositions out o).1 ∈ V ∧ (p.liftedPositions out o).2 ∈ V)
    let pair p := uvTaggedLiftedPairTerms G S O cut r out root i j k p ix
    let row := uvTaggedReleasedPairRow G S O cut r out o i j k
    (uvTaggedNativeCovarianceJet G S O cut r out n i j).coeff k =
      ((if k = 0 then fast 0 else 0) + ∑ p ∈ retained, (pair p).1) +
        ((if k = 0 then ∑' γ : {γ : Γ[T] // γ ∉ ({0} : Finset Γ[T])}, fast γ.val else 0) +
          (∑ p ∈ retained, (pair p).2) + ∑' p : {p // p ∉ retained}, row p.val) := by
  intro o fast retained pair row
  let ho := physicalT3_uvMatchedSiteLift_project T root
  have hfast := (physicalTorusOuterFastImage_hasSum S i j _ _
    (ho (rgBerezinCoordinateIndex T i)) (ho (rgBerezinCoordinateIndex T j))).2
  change HasSum fast _ at hfast
  have hsplit := hfast.summable.sum_add_tsum_subtype_compl ({0} : Finset Γ[T])
  have hf : witnessMovingPhysicalSiteCovariance T S.family S.member G.twist i j =
      fast 0 + ∑' γ : {γ : Γ[T] // γ ∉ ({0} : Finset Γ[T])}, fast γ.val := by
    rw [← hfast.tsum_eq]
    simpa only [Finset.sum_singleton] using hsplit.symm
  have hp : ∀ p ∈ retained, row p = (pair p).1 + (pair p).2 := by
    intro p hp
    obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hp).2
    exact releasedPair_eq_liftedPairTerms G S O hO hM hC cut r out root i j k p ix hx hy
  have hs := uvTaggedNativeCovarianceJet_coeff_eq_retained_add_omitted
    G S O cut r out o ho i j hk retained
  dsimp only at hs
  change _ = (if k = 0 then _ else _) +
    ((∑ p ∈ retained, row p) + ∑' p : {p // p ∉ retained}, row p.val) at hs
  rw [hs, hf, Finset.sum_congr rfl hp, Finset.sum_add_distrib]
  split_ifs <;> abel

/-- The two polynomial jets of a native entry, using an independent patch
mask at each order. The zero-period fast line is included just once. -/
@[expose] noncomputable def uvTaggedLiftedCovarianceJets
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) (i j : Fin (Fintype.card X[T])) (n : ℕ)
    (F : ℕ → Finset (UVTaggedReleasedPairAddress T d))
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) : Polynomial ℂ × Polynomial ℂ :=
  let o := physicalT3UVMatchedSiteLift T root
  let fast := physicalTorusOuterFastImage S (o (rgBerezinCoordinateIndex T i))
    (o (rgBerezinCoordinateIndex T j))
  let keep k := (F k).filter (fun p =>
    (p.liftedPositions out o).1 ∈ V ∧ (p.liftedPositions out o).2 ∈ V)
  let term k p := uvTaggedLiftedPairTerms G S O cut r out root i j k p ix
  let row := uvTaggedReleasedPairRow G S O cut r out o i j
  (uvCompensatorJet n (fun k => (if k = 0 then fast 0 else 0) + ∑ p ∈ keep k, (term k p).1),
   uvCompensatorJet n (fun k =>
      (if k = 0 then ∑' γ : {γ : Γ[T] // γ ∉ ({0} : Finset Γ[T])}, fast γ.val else 0) +
        (∑ p ∈ keep k, (term k p).2) + ∑' p : {p // p ∉ keep k}, row k p.val))

/-- An independent equality through the compensator cutoff determines the
two jets before using the covariance in a determinant or selected line. -/
theorem uvCompensatorJet_eq_add_of_coeff {n : ℕ} (f principal remainder : ℕ → ℂ)
    (h : ∀ k ≤ n, f k = principal k + remainder k) :
    uvCompensatorJet n f = uvCompensatorJet n principal + uvCompensatorJet n remainder := by
  simp only [uvCompensatorJet, ← Finset.sum_add_distrib, ← map_add]
  exact Finset.sum_congr rfl fun k _ => congrArg (Polynomial.monomial k.val)
    (h k.val (Nat.le_of_lt_succ k.isLt))

/-- The selected-line and residual entries take the same split on the
original torus positions and their common lifted section. -/
theorem uvTaggedNativeCovarianceJet_eq_liftedJets
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) (i j : Fin (Fintype.card X[T])) (n : ℕ)
    (F : ℕ → Finset (UVTaggedReleasedPairAddress T d))
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let split := uvTaggedLiftedCovarianceJets G S O cut r out root i j n F ix
    uvTaggedNativeCovarianceJet G S O cut r out n i j = split.1 + split.2 := by
  intro split
  unfold split uvTaggedLiftedCovarianceJets uvTaggedNativeCovarianceJet
  dsimp only
  apply uvCompensatorJet_eq_add_of_coeff
  intro k hk
  have he := uvTaggedNativeCovarianceJet_coeff_eq_liftedWindow_add_complements G S O hO hM hC
    cut r out root i j hk (F k) ix
  simpa only [uvTaggedNativeCovarianceJet, uvCompensatorJet_coeff _ _ hk] using he

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
