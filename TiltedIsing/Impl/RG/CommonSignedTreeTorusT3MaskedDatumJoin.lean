-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalDatumJoin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMaskedGaussianReadout
import Mathlib.Tactic

/-! # Finite signed datum comparison with the masked torus evaluator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 PhysicalT3Successor

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The quotient covariance in the masked evaluator is the physical
regular pairing on the black and white occurrence slots of a channel.
This reads the same site and derivative labels for residual entries. -/
theorem physicalT3_quotientShellPairing_eq_physicalPairing
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ)
    (l r : FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let b := ((jetBlackLabel l.1, l.2.1), l.2.2)
    let w := ((jetWhiteLabel r.1, r.2.1), r.2.2)
    quotientShellPairing G A V k b w =
      physicalTorusPairing (torusFirstStepModePeriodLattice T) (G.flavorTwist A) A k
        (PhysicalT2BulkHistory.state A V k).1 b w := by
  intro b w
  rw [physicalTorusPairing_eq_grid G A k (PhysicalT2BulkHistory.state A V k).1 l r]
  have hb (v : Fin 2) : infraredLabelFlavor (jetBlackLabel v) = v := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetBlackLabel] <;> omega
  have hw (v : Fin 2) : infraredLabelFlavor (jetWhiteLabel v) = v := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetWhiteLabel] <;> omega
  have hτ : G.flavorTwist (physicalNativeShellChart A) = G.flavorTwist A := rfl
  simp only [quotientShellPairing, b, w, finiteVolumeBBFSiteLeg, hb, hw, hτ, Prod.mk.eta]

/-- At an upper production datum, the independent masked Gaussian
preparation supplies the ordered torus children at their original site
words. The plane binding and the short address equivalence give the
signed split on the native weights. The plane pairing uses the same
native chart and history as the torus pairing. The upper datum can
have degree zero for the scalar comparison. -/
theorem physicalT3MaskedDatumSub_eq_classSums_of_P3b_and_shortEquiv
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (D₀ : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (weights : LiquidHoneycombWeights)
    {T : RGTorusShape} (hT : T ∈ D₀.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (Supper : Finset (Fin (q + q) → JetLeg × Q[T]))
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    {nSite dSite : ℕ} (Cplane : Matrix (Fin nSite) (Fin nSite) ℂ)
    (loc : HexVertex → Fin nSite) (emit : GeneratorSpace nSite →ₗ[ℂ] GeneratorSpace dSite)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ) (sites : ℕ ≃ HexCoord)
    (Fplane : PhysicalT3PlanePrefixCutoff)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (J : JetKernel (movingNativeChart O).shell.p)
    (gc : JetKernelOneStepPairingData (movingNativeChart O).shell.p)
    (Vplane : SourceWord → Raw)
    (hP3b : PhysicalT3PlanePreparedBinding (physicalKernelChart (movingNativeChart O) false)
      Fplane (fun j => (PhysicalT2BulkHistory.state (movingNativeChart O) V j).1) l gc
      (physicalT3PlaneOuterRaw J sites orders
        (physicalT3PlaneOuterOrder D₀ β ξ weights Cplane loc emit inputs)) k Vplane)
    {m : ℕ} (source : Fin (m + 1) → E) (image : Fin m → rgPeriodLattice T.basis)
    (α : Fin n → JetLeg) (x : Fin n → Q[T]) (xPlane : Fin n → Pt) :
    let A := movingNativeChart O
    let D := physicalKernelChart A false
    let H := fun j => (PhysicalT2BulkHistory.state A V j).1
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let Duv := preparedUVResidualDiagonal G S O 0
    let U := maskedGaussianPreparation G A V R (F.pointwise D₀ β ξ hT cut G.twist G C L Duv) k
    let K := physicalT3QuotientTaylorChild U 0 (quotientSourceDirection E)
    let Fibre := PreparedQuotientAtom G R (F.Atom G) k
    let amplitude := preparedQuotientAtomWeight G A V R
      (F.atomWeight D₀ β ξ hT cut G.twist G C L Duv) k
    let word := List.ofFn (Subtype.val ∘ source)
    let planeWord := List.ofFn (vacuumLiftedSourceEdge T (Subtype.val ∘ source) image)
    let Γ := torusFirstStepModePeriodLattice T
    let Splane := (Fplane.shell k).internal q
    let g := quotientShellPairing G A V k
    let gPlane := (D.pair (H k)).value
    let upper := physicalT3PlaneOuterOrderRows D₀ β ξ weights Cplane loc emit inputs
    let prepared := physicalT3PlanePreparedRows D Fplane H l gc
      (physicalT3PlaneOuterRawRows J sites orders upper) k
    let plane := physicalT3PlaneVertexRows a planeWord Splane mask gPlane
      (fun _ => prepared) α xPlane
    let child := physicalT3PreparedChildWordAt Γ a word Supper α x
    let N := Σ p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ Supper),
      (i : Fin (s + 1)) → {h : Fibre (subword word p.1 i) (child p i) //
        mask i (Prod.fst ∘ (child p i).2)}
    let value (row : N) :=
      let p := row.1
      let p' := physicalT3QuotientProductionEquiv Γ a word Supper p
      (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
          p.2.2.2.1.val p.2.2.2.2.val) *
        ∏ i, amplitude (subword word p.1 i) (child p i) (row.2 i).val
    letI planeFinite : Fintype plane.Index := plane.finite
    ∀ (lengthN : N → Option ℝ) (lengthP : plane.Index → Option ℝ)
      (short : {p // physicalT3TorusClass T (lengthN p) = .matchedShort} ≃
        {p // physicalT3PlaneClass T (lengthP p) = .matchedShort}),
    physicalT3FiniteQuotientContraction Γ a word Supper g
        (fun i w v => if mask i (Prod.fst ∘ v) then K w ⟨(a.words i).length, v⟩ else 0) α x -
        physicalT3PlaneFiniteVertex a planeWord Splane mask gPlane (fun _ => Vplane) α xPlane =
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .matchedShort},
        (value p.val - plane.amplitude (short p).val)) +
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .longTorus}, value p.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .longPlane}, plane.amplitude p.val) +
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .firstExceptional}, value p.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .omitted}, plane.amplitude p.val) := by
  intro A D H C L Duv U K Fibre amplitude word planeWord Γ Splane g gPlane upper prepared plane child N
    value lengthN lengthP short
  letI planeRowsFinite : Fintype plane.Index := plane.finite
  have hTorus : physicalT3FiniteQuotientContraction Γ a word Supper g
      (fun i w v => if mask i (Prod.fst ∘ v) then K w ⟨(a.words i).length, v⟩ else 0) α x =
      ∑ row : N, value row := by
    rw [show (∑ row : N, value row) = _ from Fintype.sum_sigma _]
    exact physicalT3FiniteQuotientContraction_eq_occurrences_of_preparedBinding
      Γ a heven word Supper g (fun i v => mask i (Prod.fst ∘ v)) K Fibre amplitude
      (physicalMaskedGaussianChild_taylor_eq_atomSum D₀ β ξ hT G S O cut r out F V R k) α x
  have hOuter := physicalT3PlaneOuterRawRows_total_of_orderTotals J sites orders
    (physicalT3PlaneOuterOrder D₀ β ξ weights Cplane loc emit inputs) upper
    (physicalT3PlaneOuterOrderRows_total D₀ β ξ weights Cplane loc emit inputs)
  have hPlane : plane.total =
      physicalT3PlaneFiniteVertex a planeWord Splane mask gPlane (fun _ => Vplane) α xPlane := by
    apply physicalT3PlaneVertexRows_total_of_childTotals a heven
    intro i w n α x
    exact (physicalT3PlanePreparedRows_total_of_outerTotals D Fplane H l gc _ _
      hOuter k w n α x).trans (hP3b w n α x)
  rw [hTorus, ← hPlane]
  exact physicalT3_cutoffSub_eq_classSums_of_shortEquiv T lengthN lengthP value plane.amplitude short

end TiltedIsing.Impl.RG.Packet3

