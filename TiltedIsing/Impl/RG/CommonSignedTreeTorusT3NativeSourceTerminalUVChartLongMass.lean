-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLongReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSmoothSeriesSize
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusRooted
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
import Mathlib.Tactic

/-! # Sum of the long regular torus rows at the smooth receiving weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Bound the long regular smooth rows by the rooted selected-line mass
at the increased rate. The receiving slots keep their original degree
weight and both factorials precede the sum over orders and allocations. -/
theorem physicalT3_uvSmoothChart_longMass_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M a κ ρ s L v c H : ℝ} (hη : 0 < η) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hL : 0 ≤ L) (hv : 0 < v) (hc : 0 ≤ c) (hH : D.shapeConstant ≤ H)
    (Gline δ : ℝ≥0∞) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let α := κ * Real.sqrt s
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (w : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p w)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) w q)
    let t := 2 * L * firstStepPlanarWeightedNorm α f * ρ * Real.sqrt s
    let K := 4 * Real.exp 4
    let base (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
        (fun _ : Fin 1 => p) 0).length : ℝ))) *
        ENNReal.ofReal ((if p.isRight then a else 1) * uvUnaryTorusPatchActivity Q hT cut.cutoff.weights G.twist η M chart p)
    let reserve (p : TorusFirstTreesInput T J[T,E]) :=
      Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport p).card + 2 * c * vacuumTorusInputSize p)
    let line x y := ENNReal.ofReal K *
      (2 * vacuumTorusSelectedSupportLine T ((κ+c) * Real.sqrt s) C x y)
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix cut.cutoff.weights G.twist).det‖ ≠ 0) →
    Summable (fun x => firstIntegrationSpatialWeight α x * ‖f x‖) →
    (∀ w, firstStepTorusWeightedNorm Γ[T] α (torusFirstStepMovingPeriodicRow T G.twist (g w)) ≤ L) →
    (∀ i : PhysicalT3UVChartFibre T e, uvPrincipalAllocatedPatchPrice (E := E) C
      chart cut.cutoff.weights G.twist η M (i.2.2.2.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, line x y) ≤ Gline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (reserve p) * base p) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    4 * (Gline * δ / ENNReal.ofReal v) ≤ 1/4 →
    let I := {i : {i : PhysicalT3UVChartFibre T e // VacuumRegularInputs D i.2.2.1.val} //
      let b := physicalT3_uvSmoothChartRegularHistory D e i.val i.property
      vacuumTreeSystole T / 4 ≤ b.treeLength hT (b.shortestLift hT)}
    (∑' i : I, ENNReal.ofReal (physicalT3_uvSmoothChartChargedMass D β ξ hT G S O cut r o e κ ρ s a i.val.val)) ≤
      12 * δ * (ENNReal.ofReal (Real.exp (-c * (Real.sqrt (1 / (24 * H)) *
        Real.sqrt ((T.scale : ℝ) * s)))) / ENNReal.ofReal (s^2)) := by
  intro C α f g t K base reserve line hdet hf hg hpatch hline hroot hbranch I
  let gain := Real.exp (-c * (Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s)))
  let rate := (κ+c) * Real.sqrt s
  let z := ENNReal.ofReal gain / ENNReal.ofReal (s^2)
  let mass := physicalT3_uvSmoothChartChargedMass D β ξ hT G S O cut r o e κ ρ s a
  let U (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) :=
    {p : Fin (k+1) → TorusFirstTreesInput T J[T,E] // VacuumTorusAllocationIncident e owner p}
  let R (i : PhysicalT3UVChartFibre T e) := VacuumRegularInputs D i.2.2.1.val
  let long (i : PhysicalT3UVChartFibre T e) (hi : R i) :=
    let b := physicalT3_uvSmoothChartRegularHistory D e i hi
    vacuumTreeSystole T / 4 ≤ b.treeLength hT (b.shortestLift hT)
  let F (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : U k owner) :=
    {h : UVNativeTupleHistory p.val // ∃ hi : R ⟨k,owner,p,h⟩, long ⟨k,owner,p,h⟩ hi}
  have ht : 0 ≤ t := by
    have hn : 0 ≤ firstStepPlanarWeightedNorm α f :=
      tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    dsimp only [t]
    positivity
  have hgain : 0 ≤ gain := Real.exp_nonneg _
  have hsym (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : line x y = line y x := by
    dsimp only [line, vacuumTorusSelectedSupportLine]
    rw [add_comm]
  have hterm (i : PhysicalT3UVChartFibre T e) (hi : R i) (hl : long i hi) :
      ENNReal.ofReal (mass i) ≤ z * (ENNReal.ofReal (∏ v, reserve (i.2.2.1.val v)) *
        (ENNReal.ofReal (t^i.2.2.2.degree) * ENNReal.ofReal
          (i.2.2.2.selectedReserve rate * (a^(m+1) *
            ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C e
              (i.2.2.2.assign (n := 1) (fun _ => 0)) i.2.1‖)))) := by
    let h := i.2.2.2
    let A := h.assign (n := 1) (fun _ => 0)
    let b₀ := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C e A i.2.1
    let b := ((a^(m+1) : ℝ) : ℂ) * b₀
    let src j := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val)).1.val.1
    let emit (j : Fin h.degree) := torusFirstStepModeQuotientEquiv T (h.emitter j).2.1
    have hw := physicalT3_uvSmoothOutgoingWord_chartMass_le_of_gridRows G S O hO cut r hr o ho A
      src b hκ hρ hs hL hf hg
    have he : mass i ≤ Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src emit))) *
        ‖b‖ * t^h.degree / s^2 := by
      apply le_trans (le_of_eq _) hw
      dsimp only [mass, physicalT3_uvSmoothChartChargedMass]
      apply Finset.sum_congr rfl
      intro w _
      let shift := Equiv.piCongrRight (fun j : Fin h.degree => Equiv.addRight (emit j))
      exact (Equiv.sum_comp shift _).symm
    have hp := physicalT3_uvSmoothChart_longSpatial_le D hT e i hi hκ hs.le hs₁ hH hc hl
    change Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src emit))) ≤
      gain * ((∏ v, reserve (i.2.2.1.val v)) * h.selectedReserve rate) at hp
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (norm_nonneg b)) (pow_nonneg ht h.degree)
    refine (ENNReal.ofReal_le_ofReal (he.trans (div_le_div_of_nonneg_right hmul (sq_nonneg s)))).trans_eq ?_
    have hReserve : 0 ≤ ∏ v, reserve (i.2.2.1.val v) :=
      Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    have hsel := UVNativeTupleHistory.selectedReserve_nonneg rate h
    have hb : ‖b‖ = a^(m+1) * ‖b₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ha.le _)]
    rw [hb, ENNReal.ofReal_div_of_pos (by positivity : 0 < s^2)]
    change _ = z * (ENNReal.ofReal (∏ v, reserve (i.2.2.1.val v)) *
      (ENNReal.ofReal (t^h.degree) * ENNReal.ofReal (h.selectedReserve rate * (a^(m+1) * ‖b₀‖))))
    simp only [z, div_eq_mul_inv, ENNReal.ofReal_mul hgain, ENNReal.ofReal_mul hsel,
      ENNReal.ofReal_mul (mul_nonneg hgain (mul_nonneg hReserve hsel)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hgain (mul_nonneg hReserve hsel))
        (mul_nonneg (pow_nonneg ha.le _) (norm_nonneg b₀))),
      ENNReal.ofReal_mul hReserve]
    ac_rfl
  have hOrder k (owner : Fin (m+1) → Fin (k+1)) :
      (∑' p : U k owner, ∑' h : F k owner p, ENNReal.ofReal (mass ⟨k,owner,p,h.val⟩)) ≤
        δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) * z := by
    let row (p : U k owner) (h : F k owner p) : ℂ := (mass ⟨k,owner,p,h.val⟩ : ℝ)
    have hnonneg (i : PhysicalT3UVChartFibre T e) : 0 ≤ mass i := by
      unfold mass physicalT3_uvSmoothChartChargedMass
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hn (p : U k owner) (h : F k owner p) :
        ‖row p h‖ = mass ⟨k,owner,p,h.val⟩ :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (hnonneg _))
    have hbound := physicalFieldSplit_torusAllocated_mass_le_of_tupleBounds T e owner
      (fun p => ENNReal.ofReal (reserve p) * base p) line hsym hv Gline δ hline hroot hbranch z
      (F k owner) row
    simp only [ENNReal.tsum_sigma', hn] at hbound
    apply hbound
    intro p
    let B (h : UVNativeTupleHistory p.val) := ENNReal.ofReal (t^h.degree) *
      ENNReal.ofReal (h.selectedReserve rate * (a^(m+1) *
        ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C e
          (h.assign (n := 1) (fun _ => 0)) owner‖))
    let P := ENNReal.ofReal (∏ j, reserve (p.val j))
    calc
      _ ≤ ∑' h : F k owner p, z * (P * B h.val) :=
        ENNReal.tsum_le_tsum fun h => hterm ⟨k,owner,p,h.val⟩ h.property.choose h.property.choose_spec
      _ ≤ ∑' h : UVNativeTupleHistory p.val, z * (P * B h) :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (f := (Subtype.val : F k owner p → UVNativeTupleHistory p.val)) Subtype.val_injective
          (fun h => z * (P * B h))
      _ = z * (P * ∑ h, B h) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_fintype]
      _ ≤ _ := by
        have hTuple := physicalT3_uvSourcedTuple_mass_le_of_patchPrices Q hT cut G.twist C e owner
          p.val chart hη ha ha₁ ht hdet (fun h => hpatch ⟨k,owner,p,h⟩) (α := rate)
        have hP : P = ∏ j, ENNReal.ofReal (reserve (p.val j)) :=
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)
        rw [firstBulkPatternTupleWeight_mul, ← hP, mul_div_assoc, mul_div_assoc, mul_comm _ z]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTuple bot_le) bot_le
  let move (i : I) : Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : U k owner), F k owner p :=
    ⟨i.val.val.1,i.val.val.2.1,i.val.val.2.2.1,i.val.val.2.2.2, i.val.property, i.property⟩
  have hinj : Function.Injective move := by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg
      (fun x : Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : U k owner), F k owner p =>
        (⟨x.1,x.2.1,x.2.2.1,x.2.2.2.val⟩ : PhysicalT3UVChartFibre T e)) hij
  calc
    _ ≤ ∑' (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : U k owner) (h : F k owner p),
        ENNReal.ofReal (mass ⟨k,owner,p,h.val⟩) := by
      simpa only [ENNReal.tsum_sigma'] using
        (ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun x => ENNReal.ofReal (mass ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.val⟩)))
    _ ≤ ∑' (k : ℕ), ∑ _ : Fin (m+1) → Fin (k+1), δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) * z := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun owner _ => hOrder k owner
    _ ≤ 12 * δ * z := by
      have hnum (k : ℕ) :
          (((k+1 : ℝ)^(m+1) / (m+1).factorial) * (1/4)^k) ≤ 3 * (3/4)^k := by
        have h := Real.pow_div_factorial_le_exp (k+1 : ℝ) (show 0 ≤ (k+1 : ℝ) by positivity) (m+1)
        have hExp : Real.exp (k+1 : ℝ) = Real.exp 1 * Real.exp 1 ^ k := by
          rw [add_comm, Real.exp_add, ← Real.exp_nat_mul, mul_one]
        rw [hExp] at h
        have hB : Real.exp 1 * Real.exp 1^k ≤ 3 * (3 : ℝ)^k :=
          mul_le_mul Real.exp_one_lt_three.le
            (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _)
            (pow_nonneg (Real.exp_nonneg _) _) (by norm_num)
        calc
          _ ≤ (3 * (3:ℝ)^k) * (1/4)^k := mul_le_mul_of_nonneg_right (h.trans hB) (by positivity)
          _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
      have hnumENN (k : ℕ) :
          ((k+1 : ℝ≥0∞)^(m+1) / ((m+1).factorial : ℝ≥0∞)) * (1/4)^k ≤ 3 * (3/4)^k := by
        have h := ENNReal.ofReal_le_ofReal (hnum k)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3/4)] at h
        simpa [ENNReal.ofReal_add, ENNReal.ofReal_div_of_pos] using h
      calc
        _ ≤ ∑' k : ℕ, δ * (3 * (3/4)^k) * z := by
          apply ENNReal.tsum_le_tsum
          intro k
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
          rw [show ((k+1 : ℝ≥0∞)^(m+1)) * (δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) * z) =
            δ * (((k+1 : ℝ≥0∞)^(m+1) / ((m+1).factorial : ℝ≥0∞)) * (1/4)^k) * z by
              simp only [div_eq_mul_inv]; ac_rfl]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnumENN k) bot_le) bot_le
        _ = _ := by
          simp only [← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have he : (1 - (3/4 : ℝ≥0∞))⁻¹ = 4 := by
            rw [show (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4 : ℝ) by
                  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
                  norm_num,
                ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 3/4),
                ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1-3/4)]
            norm_num
          rw [he]
          ring

end TiltedIsing.Impl.RG.Packet3
