-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularOriginalSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortReservedSum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- The reserved all-order sum bounds the alternating comparison on the
positive short lifts sent to the original planar chart. -/
theorem physicalT3_uvSmoothAlternating_shortSum_of_slotReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    {κ ρ s t Kprice η reserve L charge B : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (ht : 0 ≤ t) (hK : 1 ≤ Kprice) (hη : 0 < η)
    (hReserve : t * Kprice + 2 * κ * Real.sqrt s ≤ reserve)
    (f : HexCoord → ℝ) (hf : ∀ x, 0 ≤ f x)
    (A : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (δ Z : ℝ≥0∞) (hCharge : 0 < charge) (hB : 0 ≤ B)
    (hBudget : 12 * δ * Z ≤ ENNReal.ofReal (charge * B)) :
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let J := Σ i : I, (a i).Lifts hT
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {k : K // VacuumPlanarTupleRegular D k.2.2.1}
    let positive (j : J) := 2 ≤ j.1.val.2.2.2.degree
    let pick (i : I) := (a i).shortestLift hT
    let isShort (j : J) := (a j.1).treeLength hT j.2 < vacuumTreeSystole T / 4
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let torus (i : I) := alt (physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i.val)
    let p (k : R) := alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
      (Subtype.val ∘ w) k.val.2.1 k.val.2.2.1 k.val.2.2.2.val
        (Nat.sub_add_cancel k.val.2.2.2.property) src κ ρ s hρ hs)
    let α := κ * Real.sqrt s
    let activity (q : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))) :=
      ENNReal.ofReal (Real.exp (-reserve * ((physicalTorusOuterWords (fun _ : Fin 1 => q) 0).length : ℝ))) * A q
    let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
      fun i j => (vacuumShortQuotientLine T f (rgBerezinCoordinateIndex T i)
        (rgBerezinCoordinateIndex T j) : ℂ)
    Summable (fun x => firstIntegrationSpatialWeight α x * f x) →
    (∑' x, firstIntegrationSpatialWeight α x * f x) ≤ L →
    (∀ x, (∑' q, if x ∈ torusFirstTreesInputSupport q then
      A q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) (torusFirstTreesInputSupport q)
      else 0) ≤ δ) →
    4 * (ENNReal.ofReal (8 * Kprice * L) * δ / ENNReal.ofReal η) ≤ 1/4 →
    ∀ (F : Subtype positive ≃ R),
    let Short := {i : I // isShort ⟨i,pick i⟩ ∧ 2 ≤ i.val.2.2.2.degree}
    let difference (i : Short) := ‖torus i.val - p (F ⟨⟨i.val,pick i.val⟩,i.property.2⟩)‖
    let bound (i : I) :=
      let q := i.val.2.2.1.val
      let h := i.val.2.2.2
      (ENNReal.ofReal (t^h.degree) *
        (h.selectedMass α C * (ENNReal.ofReal (Kprice^(h.degree + i.val.1)) *
          ∏ v, ENNReal.ofReal (Real.exp (2*α*(torusFirstTreesInputSupport (q v)).card)) *
            activity (q v)))) /
        ((i.val.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) * Z
    (∀ i : Short, ENNReal.ofReal (charge * difference i) ≤ bound i.val) →
    Summable difference ∧ (∑' i, difference i) ≤ B := by
  classical
  intro Γ src I a J K R positive pick isShort alt torus p α activity C hSum hMass hRoot hBranch
    F Short difference bound hPoint
  let plane (j : J) := if hj : positive j then p (F ⟨j,hj⟩) else 0
  let M := {i : I // isShort ⟨i,pick i⟩}
  let incl : Short → M := fun i => ⟨i.val,i.property.1⟩
  have hIncl : Function.Injective incl := fun _ _ h =>
    Subtype.ext (congrArg (fun i : M => i.val) h)
  let f₀ (i : M) := ‖torus i.val - plane ⟨i.val,pick i.val⟩‖
  have hRead (i : Short) : f₀ (incl i) = difference i := by
    let j : J := ⟨i.val,pick i.val⟩
    have hj : positive j := i.property.2
    have hvalue : plane j = p (F ⟨j,hj⟩) := dite_eq_left hj
    exact congrArg (fun value => ‖torus i.val - value‖) hvalue
  have hPoint' (i : M) : ENNReal.ofReal (charge * f₀ i) ≤ bound i.val := by
    by_cases hd : 2 ≤ i.val.val.2.2.2.degree
    · let ip : Short := ⟨i.val,i.property,hd⟩
      exact (congrArg (fun x => ENNReal.ofReal (charge*x)) (hRead ip)).le.trans (hPoint ip)
    · have hz : torus i.val = 0 :=
        physicalT3_uvSmoothAlternatingChartRow_eq_zero_of_degree_lt_two D β ξ hT G S O
          cut r o w src hρ hs i.val.val (lt_of_not_ge hd)
      have hp : plane ⟨i.val,pick i.val⟩ = 0 := dite_eq_right hd
      have hZero : f₀ i = 0 := (congrArg₂ (fun x y => ‖x-y‖) hz hp).trans (by simp)
      rw [hZero, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
  obtain ⟨hAbs, hBound⟩ :=
    physicalT3_uvSmoothChart_shortNorm_le_of_slotReserve_and_selectedMass
      D hT w f hf hκ hs.le ht hK hη hReserve A δ Z hCharge hB hBudget
      hSum hMass hRoot hBranch torus plane hPoint'
  have hEq : f₀ ∘ incl = difference := funext hRead
  rw [← hEq]
  exact ⟨hAbs.comp_injective hIncl, (tsum_comp_le_tsum_of_inj hAbs (fun _ => norm_nonneg _) hIncl).trans hBound⟩

end TiltedIsing.Impl.RG.Packet3
