-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldRetainedWaves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOmittedPlanar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOutputMass

/-! # Bare planar retained rows on the original endpoint words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The retained gauge-free wave at an original plane occurrence.
The reflected field convention emits a white generator from a black
site and a black generator from a white site. This formula uses the
same two active Fourier masks and absorbed reciprocal as the torus. -/
@[expose] noncomputable def physicalFieldBarePlanarRetainedWave
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (p : HexVertex) : GeneratorSpace G.modes :=
  let Γ := torusFirstStepModePeriodLattice T
  let A := physicalNativeShellChart (movingNativeChart O)
  let q (D : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  let g := torusFirstStepModeGauge G.twist
  let x := torusFirstStepModeCoordinates p.1
  let scale i := if i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧
      i ∈ coefficientRgRetainedCutoffModes A (if j = 0 then 0 else 1) (q A)
    then (physicalTorusUVJetFactor G S O j i)⁻¹ else 0
  let wave (i : Fin G.modes) (x : HexCoord) := Complex.exp
    (Complex.I * (momentumPairing (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) (x.1, x.2) : ℂ))
  (torusFirstStepGeneratorColorEquiv G.modes).symm
    (fun i => if p.2 then 0 else scale i * (-(f⁻¹ * g) * wave i x),
      fun i => if p.2 then scale i * (-(f * N⁻¹ * g⁻¹) * wave i (-x)) else 0)

/-- Each emitted plane coefficient costs at most two inverse square
roots of the quotient volume, uniformly in its lifted position. -/
theorem physicalFieldBarePlanarRetainedWave_norm_le_of_reserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (p : HexVertex)
    (h : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2)
    (a : Fin (2*G.modes)) :
    ‖physicalFieldBarePlanarRetainedWave G S O j p a‖ ≤
      2 / Real.sqrt (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ) := by
  let Γ := torusFirstStepModePeriodLattice T
  let N : ℝ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  have hcard : Fintype.card (HexCoord ⧸ Γ) = Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) :=
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hf : ‖f‖ = Real.sqrt N := by
    unfold f lastModeFourierNormalization
    rw [hcard, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hg : ‖torusFirstStepModeGauge G.twist‖ = 1 := by
    simp [torusFirstStepModeGauge, Complex.norm_exp, Complex.mul_re]
  have hw (i : Fin G.modes) (x : HexCoord) :
      ‖Complex.exp (Complex.I *
        (momentumPairing (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) (x.1, x.2) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  let A := physicalNativeShellChart (movingNativeChart O)
  let q (D : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
  let keep i := i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧
    i ∈ coefficientRgRetainedCutoffModes A (if j = 0 then 0 else 1) (q A)
  let d i := (physicalTorusUVJetFactor G S O j i)⁻¹
  let wave (i : Fin G.modes) (x : HexCoord) := Complex.exp
    (Complex.I * (momentumPairing (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) (x.1, x.2) : ℂ))
  let x := torusFirstStepModeCoordinates p.1
  let g := torusFirstStepModeGauge G.twist
  let B (i : Fin G.modes) := if p.2 then 0 else (if keep i then d i else 0) * (-(f⁻¹ * g) * wave i x)
  let W (i : Fin G.modes) := if p.2 then (if keep i then d i else 0) * (-(f * (N : ℂ)⁻¹ * g⁻¹) * wave i (-x))
    else 0
  change ‖(if ha : a.val < G.modes then B ⟨a.val, ha⟩ else W ⟨a.val - G.modes, by omega⟩)‖ ≤ _
  have hscale (i : Fin G.modes) : ‖if keep i then d i else 0‖ ≤ 2 := by
    split
    · exact physicalTorusUVJetFactor_inv_norm_le_of_reserve G S O j i (h i)
    · simp
  have hB (i : Fin G.modes) : ‖B i‖ ≤ 2 / Real.sqrt N := by
    unfold B
    split
    · simp only [norm_zero]
      positivity
    · rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_inv, hf, hg, hw, mul_one, mul_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hscale i) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hW (i : Fin G.modes) : ‖W i‖ ≤ 2 / Real.sqrt N := by
    unfold W
    split
    · rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, norm_inv, norm_inv,
        hf, hg, hw, Complex.norm_real, Real.norm_of_nonneg hN.le, inv_one, mul_one, mul_one]
      have he : Real.sqrt N * N⁻¹ = (Real.sqrt N)⁻¹ := by
        have hs := (Real.sqrt_pos.mpr hN).ne'
        field_simp
        exact Real.sq_sqrt hN.le
      rw [he, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hscale i) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · simp only [norm_zero]
      positivity
  split
  · exact hB _
  · exact hW _

/-- Sum the emitted factors at an actual retained coordinate before
bounding the connected history. In particular this charges only the
two or four assigned legs of those field channels. -/
theorem physicalFieldBarePlanar_emittedMass_le_of_reserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) {t : ℕ} (p : Fin t → HexVertex) (U : Finset (Fin (2*G.modes)))
    (h : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2) :
    let K := 2 / Real.sqrt (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)
    let v := physicalFieldBarePlanarRetainedWave G S O j ∘ p
    (∑ label : Fin t → Fin (2*G.modes), ‖(∏ j, v j (label j)) * (monomialBasis G.modes).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))‖) ≤ (U.card.factorial : ℝ) * K^U.card := by
  intro K v
  exact torusFieldOutgoingAssignment_sum_norm_le v U (by unfold K; positivity)
    (fun l i _ => physicalFieldBarePlanarRetainedWave_norm_le_of_reserve G S O j (p l) h i)

/-- The full bare field history permits any original planar endpoint,
including an endpoint whose support does not embed in the torus. -/
abbrev PhysicalFieldBarePlanarHistory {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput) (n : ℕ) :=
  TorusFirstStepBBFCoordinateIndex (d := n) (firstTreeInputWordFamily (vacuumBarePlanarWords P))
    (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) l).2)

/-- The independent bare planar contraction on the field carrier.
The torus enters only in the prescribed images, mode readout and
active masks. This row requires no embedding and keeps its own Gram
determinant at the specified cutoff. -/
@[expose] noncomputable def physicalFieldBarePlanarCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin k)
    (u : VacuumPlanarTuple T e owner) (h : PhysicalFieldBarePlanarHistory u.val.1 G.modes)
    (j : Fin 2) (U : Finset (Fin (2*G.modes))) : ℂ :=
  let word := vacuumBarePlanarWords u.val.1
  let label := firstTreeInputSlotLabel word
  let n := Fintype.card (FirstTreeInputSlot word)
  let C : Matrix (Fin n) (Fin n) ℂ := fun a d =>
    physicalVacuumNativeLatticeRow S.family S.member O j
      (torusFirstStepModeCoordinates (label a).1 - torusFirstStepModeCoordinates (label d).1)
  let marks := vacuumLiftedSourceEdge T e u.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 v)
    (sourceAllocatedDirections owner marks v)
  (Nat.factorial (m+1) : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * (∏ v, amp v) *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun l => !(label l).2) id id (physicalFieldBarePlanarRetainedWave G S O j ∘ label) U h

/-- Omitted field histories keep the first large endpoint and the
original emitted generators, even when earlier vertices are free. -/
abbrev PhysicalFieldOmittedPlanarHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin k) (n : ℕ) :=
  Σ u : VacuumPlanarTuple T e owner, PhysicalFieldBarePlanarHistory u.val.1 n ×
    {v : Fin k //
      (∃ Q : RGPlanarPattern, u.val.1 v = .inl Q ∧
        min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) ≤ rgPlanarPatternSize Q) ∧
      ∀ w : Fin k, w < v → ∀ Q : RGPlanarPattern, u.val.1 w = .inl Q →
        (rgPlanarPatternSize Q : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)}

/-- The first-large endpoint mark is a bijective reindexing of all
omitted planar field histories, including their exterior slots. -/
noncomputable def physicalFieldOmittedPlanarHistoryEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin k) (n : ℕ) :
    PhysicalFieldOmittedPlanarHistory D (T := T) e owner n ≃
      (Σ u : {u : VacuumPlanarTuple T e owner // ¬ VacuumPlanarTupleRegular D u},
        PhysicalFieldBarePlanarHistory u.val.val.1 n) := by
  let f : PhysicalFieldOmittedPlanarHistory D (T := T) e owner n →
      (Σ u : {u : VacuumPlanarTuple T e owner // ¬ VacuumPlanarTupleRegular D u},
        PhysicalFieldBarePlanarHistory u.val.val.1 n) := fun z =>
    ⟨⟨z.1, fun hr => by
      obtain ⟨Q,hQ,hq⟩ := z.2.2.property.1
      exact (not_lt_of_ge hq) (hr z.2.2.val Q hQ)⟩,z.2.1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨u, h, mark⟩ ⟨v, h', mark'⟩ he
    have huu : u = v := congrArg (fun z => z.1.val) he
    subst v
    have he' : h = h' := eq_of_heq (Sigma.mk.inj he).2
    subst h'
    have hmark := vacuumPlanarTuple_existsUnique_firstLarge D u (f ⟨u,h,mark⟩).1.property
    have hm := hmark.unique mark.property mark'.property
    have hm' : mark = mark' := Subtype.ext hm
    subst mark'
    rfl
  · rintro ⟨u,h⟩
    obtain ⟨v,hv,_⟩ := vacuumPlanarTuple_existsUnique_firstLarge D u.val u.property
    exact ⟨⟨u.val,h,⟨v,hv⟩⟩,rfl⟩

end TiltedIsing.Impl.RG.Packet3

