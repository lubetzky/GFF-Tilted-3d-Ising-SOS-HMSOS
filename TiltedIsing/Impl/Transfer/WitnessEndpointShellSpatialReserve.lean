-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointOrderedRow
public import TiltedIsing.Impl.Transfer.WitnessEndpointPlanarLift
public import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
public import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Charging the marked pivot and the diameter on the same spatial lift -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

private theorem witnessLiftedTree_displacement_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) (f : V → ℤ × ℤ) (u v : V) :
    ‖rgIntegerDisplacement (f u - f v)‖ ≤ witnessLiftedSupportTreeLength G f ^ 2 := by
  let cost := fun e : Sym2 V => Sym2.lift
    ⟨fun a b => Real.sqrt (1 + momentumNorm (rgIntegerDisplacement (f a - f b))),
      fun a b => by
        simp only [momentumNorm, rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
        congr 2 <;> ring⟩ e
  let L := ∑ e ∈ G.edgeFinset, cost e
  have hcost (e : Sym2 V) : 0 ≤ cost e := by
    induction e using Sym2.inductionOn
    exact Real.sqrt_nonneg _
  have hL' : witnessLiftedSupportTreeLength G f = L := by
    unfold witnessLiftedSupportTreeLength
    rfl
  have hadd (a b c : V) :
      rgIntegerDisplacement (f a - f c) =
        rgIntegerDisplacement (f a - f b) + rgIntegerDisplacement (f b - f c) := by
    ext <;> simp [rgIntegerDisplacement] <;> ring
  have hstep (a b : V) : ‖rgIntegerDisplacement (f a - f b)‖ ≤ cost s(a,b)^2 := by
    have hnorm := momentumProductNorm_le (rgIntegerDisplacement (f a - f b))
    change _ ≤ Real.sqrt (1 + momentumNorm (rgIntegerDisplacement (f a - f b))) ^ 2
    rw [Real.sq_sqrt (by unfold momentumNorm; positivity)]
    linarith
  have hpath {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
      ‖rgIntegerDisplacement (f a - f b)‖ ≤ ∑ e ∈ p.edges.toFinset, cost e ^ 2 := by
    induction p with
    | nil => simp [rgIntegerDisplacement]
    | @cons a b c hab p ih =>
      rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.sum_insert]
      · rw [hadd]
        exact (norm_add_le _ _).trans (add_le_add (hstep a b)
          (ih (.mk' (List.nodup_cons.mp hp.support_nodup).2)))
      · exact fun he => (List.nodup_cons.mp hp.isTrail.edges_nodup).1
          (List.mem_toFinset.mp he)
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath u v
  rw [hL']
  refine (hpath p hp).trans ?_
  calc
    _ ≤ ∑ e ∈ G.edgeFinset, cost e ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ he => SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he)))
        (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ e ∈ G.edgeFinset, cost e * L := by
      apply Finset.sum_le_sum
      intro e he
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hcost j) he) (hcost e)
    _ = L ^ 2 := by rw [← Finset.sum_mul, pow_two]

/-- The spatial lift of an insertion pays both the shell diameter weight
and the distance from the marked vertex to the chosen pivot. Both
weights are charged to the original lifted tree, uniformly in its
number of slots (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellSpatialWeights_le_treeWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) (f : V → ℤ × ℤ)
    {m : ℕ} (slot : Fin m → V) (root pivot : V)
    (κ c s a : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ha : (2 * κ + c) * Real.sqrt s ≤ a) :
    jetPositionWeight (κ + c) s (fun j => f (slot j) - f pivot) *
        jetKernelOneStepLineWeight κ s (f root - f pivot) ≤
      Real.exp (a * witnessLiftedSupportTreeLength G f) := by
  let L := witnessLiftedSupportTreeLength G f
  have hL : 0 ≤ L := by
    unfold L witnessLiftedSupportTreeLength
    apply Finset.sum_nonneg
    intro e he
    induction e using Sym2.inductionOn
    exact Real.sqrt_nonneg _
  have hdiam : (jetPositionDiameter (fun j => f (slot j) - f pivot) : ℝ) ≤ L ^ 2 := by
    simp only [sub_eq_add_neg, jetPositionDiameter_translate]
    change jetPositionDiameter (fun j => f (slot j)) ≤ ⟨L ^ 2, sq_nonneg _⟩
    apply Finset.sup_le
    intro ij _
    exact witnessLiftedTree_displacement_le G hG f (slot ij.1) (slot ij.2)
  have hsqrt {d : ℝ} (hd : d ≤ L ^ 2) : Real.sqrt (s * d) ≤ Real.sqrt s * L := by
    calc
      _ ≤ Real.sqrt (s * L ^ 2) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)
      _ = Real.sqrt s * L := by rw [Real.sqrt_mul hs, Real.sqrt_sq hL]
  rw [jetPositionWeight, jetKernelOneStepLineWeight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (κ + c) * (Real.sqrt s * L) + κ * (Real.sqrt s * L) :=
      add_le_add (mul_le_mul_of_nonneg_left (hsqrt hdiam) (add_nonneg hκ hc))
        (mul_le_mul_of_nonneg_left (hsqrt (witnessLiftedTree_displacement_le G hG f root pivot)) hκ)
    _ = ((2 * κ + c) * Real.sqrt s) * L := by ring
    _ ≤ a * L := mul_le_mul_of_nonneg_right ha hL

/-- Passing to the Kasteleyn coordinate lattice reflects one axis.
The shell diameter and the marked pivot weight are preserved on the
same lifted word, before the boundary character is applied. -/
theorem witnessEndpoint_modeCoordinates_shellSpatialWeights
    {m : ℕ} (y : Fin m → Lozenge.HexCoord) (x p : Lozenge.HexCoord)
    (κ ℓ s : ℝ) :
    jetPositionWeight (κ + ℓ) s
        (fun j => torusFirstStepModeCoordinates (y j) - torusFirstStepModeCoordinates p) *
      jetKernelOneStepLineWeight κ s (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates p) =
    jetPositionWeight (κ + ℓ) s (fun j => y j - p) *
      jetKernelOneStepLineWeight κ s (x - p) := by
  have hn (v : Lozenge.HexCoord) :
      ‖rgIntegerDisplacement (torusFirstStepModeCoordinates v)‖ = ‖rgIntegerDisplacement v‖ := by
    simp [torusFirstStepModeCoordinates, rgIntegerDisplacement, Prod.norm_def]
  have hd : jetPositionDiameter
      (fun j => torusFirstStepModeCoordinates (y j) - torusFirstStepModeCoordinates p) =
      jetPositionDiameter (fun j => y j - p) := by
    unfold jetPositionDiameter
    apply Finset.sup_congr rfl
    intro ij _
    apply NNReal.eq
    change ‖rgIntegerDisplacement
      ((torusFirstStepModeCoordinates (y ij.1) - torusFirstStepModeCoordinates p) -
        (torusFirstStepModeCoordinates (y ij.2) - torusFirstStepModeCoordinates p))‖ =
      ‖rgIntegerDisplacement ((y ij.1 - p) - (y ij.2 - p))‖
    rw [← map_sub, ← map_sub, ← map_sub, hn]
  unfold jetPositionWeight
  rw [hd]
  simp only [jetKernelOneStepLineWeight, ← map_sub, hn]

end TiltedIsing.Impl.Transfer
