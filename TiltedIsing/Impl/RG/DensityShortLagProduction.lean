-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationContract
public import TiltedIsing.Impl.RG.DensitySelectedLongLag
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Contract
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- A retained class of occurrences bounds the unit difference when the
complementary signed sum vanishes on every common cutoff. -/
theorem Item5PrescribedExpansion.norm_unitMatrix_sub_le_of_retainedMarkedMass
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2)
    {τ B : ℝ} :
    let o := Item5Observation.unit k e v w v' w'
    let A := Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite X.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (X.unitMatrix j k e (v', w') (v, w))) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite Y.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (Y.unitMatrix j k e (v', w') (v, w))) →
    ∀ keep : A.Ix → Prop,
    (∀ F, open Classical in
      ∑ i ∈ (A.select F).filter (fun i => ¬keep i), A.coefficient i = 0) →
    (∀ F, A.markedMass D F τ keep (fun _ => ∅) ≤ B) →
    ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤ B := by
  classical
  intro o A hX hY keep hCancel hMass
  letI := Item5Cutoff.exhaustion_neBot
  refine le_of_tendsto (hY.sub hX).norm (.of_forall fun F => ?_)
  have hValue : (A.restrict F).value =
      Item5Observation.finite Y.toPrimitive F.1 F.2 j o -
        Item5Observation.finite X.toPrimitive F.1 F.2 j o :=
    (A.sum_supportedWindow F).symm.trans
      (Item5Observation.sum_addressChronological X.toPrimitive Y.toPrimitive hValid j o F)
  have hKeep : (∑ i ∈ (A.select F).filter keep, A.coefficient i) = (A.restrict F).value := by
    unfold Item5AddressFamily.restrict Item5FiniteExpansion.value
    rw [← Finset.sum_filter_add_sum_filter_not (A.select F) keep, hCancel F, add_zero]
  rw [← hValue, ← hKeep]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Item5AddressFamily.markedMass, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
    using hMass F

/-- The finite marked mass bounds the signed difference of the
carry-subtracted production unit entries. Both limits use the same
cutoff exhaustion and outgoing field units. -/
theorem Item5PrescribedExpansion.norm_unitMatrix_sub_le_of_markedMass
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2)
    {τ B : ℝ} :
    let o := Item5Observation.unit k e v w v' w'
    let A := Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite X.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (X.unitMatrix j k e (v', w') (v, w))) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite Y.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (Y.unitMatrix j k e (v', w') (v, w))) →
    (∀ F, A.markedMass D F τ (fun _ => True) (fun _ => ∅) ≤ B) →
    ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤ B := by
  intro o A hX hY hMass
  exact X.norm_unitMatrix_sub_le_of_retainedMarkedMass Y hValid j k e v w v' w'
    hX hY (fun _ => True) (fun _ => by simp) hMass

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

/-- Once the signed physical entry and the native plane entry have been
identified with the two production matrices, a positive marked budget
also bounds the finite-volume difference on the same unit column. -/
theorem packet8_eventually_unitMemory_sub_nativeBirth_le_of_markedMass
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) E)
    (A : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j k : ℕ)
    (e : CoefficientRgEdge) (a b ω : Fin 2) {τ B : ℝ} (hB : 0 < B) :
    let o := Item5Observation.unit k e a b ω ω
    let M := Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o
    let unit (v v' : Fin 2) : ℂ := if (v, v') = (a, b) then 1 else 0
    let birth (L : ℝ) := if (a, b) = (ω, ω) then nativeBirthColumn A g w L j k else 0
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite X.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (X.unitMatrix j k e (ω, ω) (a, b))) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite Y.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (Y.unitMatrix j k e (ω, ω) (a, b))) →
    (∀ F, M.markedMass D F τ (fun _ => True) (fun _ => ∅) ≤ B) →
    S.memory j k unit ω ω = Y.unitMatrix j k e (ω, ω) (a, b) →
    Tendsto birth atTop (𝓝 (X.unitMatrix j k e (ω, ω) (a, b))) →
    ∀ᶠ L in atTop, ‖S.memory j k unit ω ω - birth L‖ ≤ 2 * B := by
  intro o M unit birth hX hY hMass hMemory hBirth
  have hPlane := X.norm_unitMatrix_sub_le_of_markedMass Y hValid j k e a b ω ω hX hY hMass
  have hConv := ((tendsto_const_nhds (x := S.memory j k unit ω ω)).sub hBirth).norm
  rw [← hMemory] at hPlane
  exact ((tendsto_order.1 hConv).2 _ (hPlane.trans_lt (by linarith))).mono
    fun _ h => h.le

/-- The order-one Item 5 production comparison gives the required short-lag
rate once its two unit entries are identified with the physical memory and
the native birth limit. A single eighth-rate activity budget prices the
initial and running differences. -/
theorem packet8_eventually_unitMemory_sub_nativeBirth_le_of_unitMatrixBound
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) E)
    (A : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {j k : ℕ}
    (e : CoefficientRgEdge) (a b ω : Fin 2) {C B d : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hd : 0 < d)
    (hUnit : ‖Y.unitMatrix j k e (ω, ω) (a, b) - X.unitMatrix j k e (ω, ω) (a, b)‖ ≤
      C * Packet3.memory (1 / 4) j k *
        activities j (1 / 4) (B * d) (fun t => B * d * decay (1 / 8)^t)) :
    let unit (v v' : Fin 2) : ℂ := if (v, v') = (a, b) then 1 else 0
    let birth (L : ℝ) := if (a, b) = (ω, ω) then nativeBirthColumn A g w L j k else 0
    let path := ∑ t ∈ Finset.range (j + 1), decay (1 / 4)^(j-t) * decay (1 / 8)^t
    S.memory j k unit ω ω = Y.unitMatrix j k e (ω, ω) (a, b) →
    Tendsto birth atTop (𝓝 (X.unitMatrix j k e (ω, ω) (a, b))) →
    ∀ᶠ L in atTop, ‖S.memory j k unit ω ω - birth L‖ ≤ 4 * C * B * d * path * decay (1 / 4)^(j-k) := by
  intro unit birth path hMemory hBirth
  have hAct : activities j (1 / 4) (B * d) (fun t => B * d * decay (1 / 8)^t) =
      B * d * (decay (1 / 4)^j + path) := by
    simp only [activities, path, Packet3.memory, decay_pow, Nat.sub_zero, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hHead : decay (1 / 4)^j ≤ path := by
    simpa only [Nat.sub_zero, pow_zero, mul_one] using
      (Finset.single_le_sum (f := fun t => decay (1 / 4)^(j-t) * decay (1 / 8)^t)
        (fun t _ => mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _))
        (Finset.mem_range.mpr (Nat.zero_lt_succ j)))
  have hPath : 0 < path := (pow_pos (decay_pos _) _).trans_le hHead
  have hMemoryRate : Packet3.memory (1 / 4) j k = decay (1 / 4)^(j-k) :=
    (decay_pow _ _).symm
  rw [hAct, hMemoryRate, ← hMemory] at hUnit
  have hPlane : ‖S.memory j k unit ω ω - X.unitMatrix j k e (ω, ω) (a, b)‖ ≤
      2 * C * B * d * path * decay (1 / 4)^(j-k) := by
    refine hUnit.trans ?_
    calc
      _ ≤ C * decay (1 / 4)^(j-k) * (B * d * (path + path)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add hHead le_rfl) (mul_nonneg hB.le hd.le))
          (mul_nonneg hC.le (pow_nonneg (decay_pos _).le _))
      _ = _ := by ring
  have hPos : 0 < C * B * d * path * decay (1 / 4)^(j-k) :=
    mul_pos (mul_pos (mul_pos (mul_pos hC hB) hd) hPath) (pow_pos (decay_pos _) _)
  have hConv := ((tendsto_const_nhds (x := S.memory j k unit ω ω)).sub hBirth).norm
  refine ((tendsto_order.1 hConv).2 _ (hPlane.trans_lt ?_)).mono fun _ h => h.le
  nlinarith only [hPos]

/-- Specialize the production-observation comparison to the unit entry. -/
theorem packet8_eventually_unitMemory_sub_nativeBirth_le_of_observationBounds
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) E)
    (A : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {j k : ℕ} (hk : k ≤ j)
    (e : CoefficientRgEdge) (a b ω : Fin 2) {κ βw C η B d : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hd : 0 < d)
    (hObs : X.ObservationBounds Y κ βw C η 1 j (B * d)
      (fun t => B * d * decay (1 / 8)^t)) :
    let unit (v v' : Fin 2) : ℂ := if (v, v') = (a, b) then 1 else 0
    let birth (L : ℝ) := if (a, b) = (ω, ω) then nativeBirthColumn A g w L j k else 0
    let path := ∑ t ∈ Finset.range (j + 1), decay (1 / 4)^(j-t) * decay (1 / 8)^t
    S.memory j k unit ω ω = Y.unitMatrix j k e (ω, ω) (a, b) →
    Tendsto birth atTop (𝓝 (X.unitMatrix j k e (ω, ω) (a, b))) →
    ∀ᶠ L in atTop, ‖S.memory j k unit ω ω - birth L‖ ≤
      4 * C * B * d * path * decay (1 / 4)^(j-k) :=
  packet8_eventually_unitMemory_sub_nativeBirth_le_of_unitMatrixBound X Y S A g w e a b ω
    hC hB hd (hObs.2.2.2 rfl k hk e a b ω ω)

end TiltedIsing.Impl.RG.Weak51
