-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CutoffPreparedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeCutoffSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneVertex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowImageReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionCoordinates
import Mathlib.Tactic

/-! # The signed cutoff sum after binding the original torus child coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Compare the independent quotient contraction to the supplied
finite plane row total. The prepared-coefficient input is S-10.
The short address equivalence is the geometric input. The other
four classes retain their own native addresses and weights. -/
theorem physicalT3FiniteQuotientSub_eq_classSums_of_preparedBinding_and_shortEquiv
    {T : RGTorusShape} (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg × Q[Γ]) → Prop)
    (K : SourceWord → PhysicalT3AbsoluteQuotientWord Γ → ℂ)
    (Fibre : SourceWord → PhysicalT3AbsoluteQuotientWord Γ → Type*)
    [∀ w v, Fintype (Fibre w v)] (amplitude : ∀ w v, Fibre w v → ℂ)
    (hS10 : PhysicalT3PreparedQuotientBinding K Fibre amplitude)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) (plane : PhysicalT3PlaneRows) :
    let child := physicalT3PreparedChildWordAt Γ a word S α x
    let N := Σ p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S),
      (i : Fin (s + 1)) → {h : Fibre (subword word p.1 i) (child p i) // mask i (child p i).2}
    let value (row : N) :=
      let p := row.1
      let p' := physicalT3QuotientProductionEquiv Γ a word S p
      (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
          p.2.2.2.1.val p.2.2.2.2.val) *
        ∏ i, amplitude (subword word p.1 i) (child p i) (row.2 i).val
    letI planeFinite : Fintype plane.Index := plane.finite
    ∀ (lengthN : N → Option ℝ) (lengthP : plane.Index → Option ℝ)
      (short : {p // physicalT3TorusClass T (lengthN p) = .matchedShort} ≃
        {p // physicalT3PlaneClass T (lengthP p) = .matchedShort}),
    physicalT3FiniteQuotientContraction Γ a word S g
        (fun i w v => if mask i v then K w ⟨(a.words i).length,v⟩ else 0) α x - plane.total =
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .matchedShort},
        (value p.val - plane.amplitude (short p).val)) +
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .longTorus}, value p.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .longPlane}, plane.amplitude p.val) +
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .firstExceptional}, value p.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .omitted}, plane.amplitude p.val) := by
  intro child N value lengthN lengthP short
  letI planeRowsFinite : Fintype plane.Index := plane.finite
  have hN : physicalT3FiniteQuotientContraction Γ a word S g
      (fun i w v => if mask i v then K w ⟨(a.words i).length,v⟩ else 0) α x =
      ∑ row : N, value row := by
    rw [show (∑ row : N, value row) = _ from Fintype.sum_sigma _]
    exact physicalT3FiniteQuotientContraction_eq_occurrences_of_preparedBinding
      Γ a heven word S g mask K Fibre amplitude hS10 α x
  rw [hN]
  change (∑ row : N, value row) - (∑ p : plane.Index, plane.amplitude p) = _
  exact physicalT3_cutoffSub_eq_classSums_of_shortEquiv T lengthN lengthP value plane.amplitude short

/-- A primitive finite plane window uses one absolute site carrier at
both absorbed cutoffs. On every supported original slot the emitted
vector is the physical wave required by the fixed-image log identity. -/
theorem physicalT3PlaneWindowSiteReadout_exists
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (A : Finset TorusFirstTreesPlanarInput) :
    ∃ (n : ℕ) (site : Fin n → HexCoord) (loc : HexVertex → Fin n),
      (∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1) ∧
      ∀ j : Fin 2, ∃ emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes,
        ∀ P ∈ A, ∀ x ∈ P.support,
          emit (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
            physicalFieldBarePlanarRetainedWave G S O j x := by
  obtain ⟨n, site, loc, hloc⟩ := vacuumPlanarSpatial_exists_windowSite
    (A.biUnion fun P => P.support)
  have hsite (P : TorusFirstTreesPlanarInput) (hP : P ∈ A) (x : HexVertex) (hx : x ∈ P.support) :
      site (loc x) = torusFirstStepModeCoordinates x.1 :=
    hloc x (Finset.mem_biUnion.mpr ⟨P,hP,hx⟩)
  refine ⟨n, site, loc, hsite, ?_⟩
  intro j
  let wave (b : Bool) (i : Fin n) :=
    physicalFieldBarePlanarRetainedWave G S O j (torusFirstStepModeCoordinates.symm (site i), b)
  let emit := (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ (fun i =>
    if h : i.val < n then wave false ⟨i.val,h⟩ else wave true ⟨i.val - n, by omega⟩)
  have hb (i : Fin n) : emit (blackVector i) = wave false i := by
    have he : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
      rw [Pi.basisFun_apply]
      rfl
    rw [he]
    simp only [emit, Module.Basis.constr_basis, Fin.val_castLE, Fin.is_lt, dite_true]
  have hw (i : Fin n) : emit (whiteVector i) = wave true i := by
    have he : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
      rw [Pi.basisFun_apply]
      rfl
    have hge : ¬ n + i.val < n := by omega
    rw [he]
    simp only [emit, Module.Basis.constr_basis, dite_eq_right hge, Nat.add_sub_cancel_left]
  refine ⟨emit, fun P hP x hx => ?_⟩
  rcases x with ⟨x,b⟩
  have hloc' := hsite P hP (x,b) hx
  cases b <;> simp [hb, hw, wave, hloc']

end TiltedIsing.Impl.RG.Packet3
