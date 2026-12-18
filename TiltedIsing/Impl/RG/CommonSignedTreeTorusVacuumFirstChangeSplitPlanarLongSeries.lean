-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSelected
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeJointCount
import Mathlib.Tactic

/-! # Absolute long-plane mass across all connected orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- Sum the allocated order bound on an index that already stores its owner. -/
private theorem vacuumSigmaAllocatedOrders_norm_le
    {n : ℕ} (I : (k : ℕ) → (Fin (n+1) → Fin (k+1)) → Type*)
    (row : (Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) → ℂ)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (h : ∀ k o, (∑' z : I k o, ENNReal.ofReal ‖row ⟨k,o,z⟩‖) ≤
      ENNReal.ofReal (B * L^(n+1) * (1/4)^k * sourceAllocationFactor o)) :
    Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤ 2*B*(2*L)^(n+1) := by
  let J (k : ℕ) := Σ o, I k o
  let fibre (k : ℕ) (o : Fin (n+1) → Fin (k+1)) : {z : J k // z.1 = o} ≃ I k o :=
    { toFun := fun z => z.property ▸ z.val.2
      invFun := fun z => ⟨⟨o,z⟩,rfl⟩
      left_inv := by rintro ⟨⟨o',z⟩,ho⟩; cases ho; rfl
      right_inv := fun _ => rfl }
  have he (k : ℕ) (o : Fin (n+1) → Fin (k+1)) (z : {z : J k // z.1 = o}) :
      (⟨k,z.val⟩ : Σ k, J k) = ⟨k,o,fibre k o z⟩ := by
    rcases z with ⟨⟨o',z⟩,ho⟩
    cases ho
    rfl
  apply vacuumConnectedOrders_norm_le (fun _ z => z.1) row hB hL
    (by norm_num : (0 : ℝ) ≤ 1/4) le_rfl
  intro k o
  let f (z : I k o) := ‖row ⟨k,o,z⟩‖
  let U := B * L^(n+1) * (1/4)^k * sourceAllocationFactor o
  have hfinite : (∑' z, ENNReal.ofReal (f z)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h k o)
  have hs : Summable f := by
    have hh := ENNReal.summable_toReal hfinite
    have he (z : I k o) : (ENNReal.ofReal (f z)).toReal = f z := ENNReal.toReal_ofReal (norm_nonneg _)
    simpa only [he] using hh
  have hle : (∑' z, f z) ≤ U := by
    have hU : 0 ≤ U := by unfold U sourceAllocationFactor; positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hU, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
    exact h k o
  simp_rw [he]
  exact ⟨(fibre k o).summable_iff.mpr hs, ((fibre k o).tsum_eq f).trans_le hle⟩

/-- The named long-plane rows have joint absolute summability across
connected orders and allocations, with a rate common to the selected
moving charts and all unit twists. -/
theorem physicalVacuumTreeSplit_longPlane_jointMass_of_supportBound_and_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ L d c : ℝ, 0 < L ∧ 0 < d ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
          (O : AdaptedInfraredCutoffData) (r : ℝ) (i : ι)
          (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
          K.weights = weight i → cut.cutoff.weights = K.weights →
          S.family.source.chart = kasteleynFamilyChart (weight i) →
          firstStepFamilyMovingSupportConstant S.family.source ≤ B →
          S.family.s₀ = s → S2PhysicalChart S.family S.member O →
          (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ {E : Finset CoefficientRgEdge} {n : ℕ} (word : Fin (n+1) → E) (j : Fin 2),
            let I (k : ℕ) (owner : Fin (n+1) → Fin (k+1)) :=
              Σ (p : VacuumRegularTorusAllocatedTuple D T word owner) (h : VacuumTorusTupleHistory p.val),
                let a : VacuumRegularAllocatedHistory D T (k := k+1) word := ⟨owner,p,h⟩
                {v : a.Lifts hT // vacuumTreeSystole T / 4 ≤ a.treeLength hT v}
            let row (i : Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) :=
              physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
                (.longPlane j ⟨i.2.1,i.2.2.1,i.2.2.2.1⟩ i.2.2.2.2.val i.2.2.2.2.property)
            Summable (fun i => ‖row i‖) ∧
              (∑' i, ‖row i‖) ≤ (2*d) * (2*L)^(n+1) * Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s.val)) := by
  obtain ⟨cap,hcap,hbound⟩ :=
    physicalVacuumTreeSplit_longPlane_allocated_mass_of_supportBound_and_externalInputs
      F hexistence hparity weight B p hB hp hpressure
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  obtain ⟨a,d,c,ha,ha₁,hd,hc,hchart⟩ := hbound C s hs
  let δ := (p/16)⁻¹
  let L := max 1 δ / a
  have hL : 0 < L := div_pos (zero_lt_one.trans_le (le_max_left _ _)) ha
  refine ⟨L,d,c,hL,hd,hc,?_⟩
  filter_upwards [hchart] with β hchart
  intro D hβ ξ hξ Q T hT G cut S O r i K hw hweight hchart' hB' hFs hO hK E n word j I row
  let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s.val))
  have hpow : δ^n ≤ (max 1 δ)^(n+1) := by
    have hδ : 0 ≤ δ := by positivity
    calc
      _ ≤ (max 1 δ)^n := pow_le_pow_left₀ hδ (le_max_right _ _) _
      _ ≤ _ := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hrate (k : ℕ) (o : Fin (n+1) → Fin (k+1)) :
      (∑' z : I k o, ENNReal.ofReal ‖row ⟨k,o,z⟩‖) ≤
        ENNReal.ofReal ((d*decay) * L^(n+1) * (1/4)^k * sourceAllocationFactor o) := by
    have h := hchart hβ ξ hξ Q hT G cut S O r i K hw hweight hchart' hB' hFs hO hK word o j
    refine h.trans ?_
    have hfac : 0 ≤ sourceAllocationFactor o := by unfold sourceAllocationFactor; positivity
    have hENN : ((1/4 : ℝ≥0∞)^k) = ENNReal.ofReal ((1/4 : ℝ)^k) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp
    rw [hENN, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [L]
    rw [div_pow]
    have hgeom : (1/4 : ℝ)^k = (4 : ℝ)⁻¹ ^ k := by rw [one_div]
    rw [show (1 : ℝ)^k / 4^k = (1/4 : ℝ)^k by rw [div_pow]]
    calc
      _ ≤ decay / a^(n+1) * (d * (1/4)^k * ((max 1 δ)^(n+1) * sourceAllocationFactor o)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hfac) (by positivity)) (by positivity)
      _ = _ := by rw [hgeom]; ring
  have h := vacuumSigmaAllocatedOrders_norm_le I row (mul_nonneg hd.le (Real.exp_nonneg _)) hL.le hrate
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

end TiltedIsing.Impl.RG.Packet3

