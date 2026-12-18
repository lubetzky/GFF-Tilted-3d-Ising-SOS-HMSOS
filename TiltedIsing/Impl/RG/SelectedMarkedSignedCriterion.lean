-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMarkedReanchor
public import TiltedIsing.Impl.RG.SelectedMarkedSeedIdentification
import TiltedIsing.Impl.RG.RouteBReferenceBareOneSourceMass
import all TiltedIsing.Impl.RG.SelectedTwoSourceRestoredSeedOrder
import TiltedIsing.Impl.Reference.NativeUVProbeWord
import TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

@[expose] public section

open Classical Filter MeasureTheory
open scoped Topology ENNReal BigOperators
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

noncomputable section

private def q9SignedWeight (D : AdaptedInfraredCutoffData) (g : ℝ) (b : Bool)
    (k : ℕ) : ℂ :=
  ((g : ℂ) / (packet7C3Parameters D).discriminant)^k *
    ((packet7C3ComplexOutgoingDensity D g 0 (if b then 1 else -1))⁻¹ *
      ((((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹))

private theorem q9MarkedSeedOrderUnfold
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (t : NativeUVC3TopDilation) (col : Fin 1 → Fin 3)
    (α : Fin 2 → Bool × Bool) (k : ℕ) (L : ℝ) (hL : 0 < L) (M : ℕ) :
    let s := packet7InitialRadius D / 2
    let hs := packet7C3PositionScale_pos D
    let hT := mul_pos hs hL
    letI : Fact (0 < s * L) := ⟨hT⟩
    seedOrder D g c t (fun i => (α i, JetMultiIndex.zero)) col (.inl 0) k Set.univ L hL M =
      ∑ b : Bool, c (col 0) b * (q9SignedWeight D g b k *
        nativeUVC3TopCoefficient (s * L) s hT hs t 0 M k
          (fun _ : Fin 1 => b) α (.inl 0) Set.univ) := by
  intro s hs hT
  simp only [seedOrder, eq_self, implies_true, ite_true, Nat.factorial_one, Nat.cast_one,
    one_mul, Fin.prod_univ_one, Finset.mul_sum]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  have hχ : (Equiv.funUnique (Fin 1) Bool).symm b = (fun _ => b) :=
    (Equiv.funUnique (Fin 1) Bool).symm_apply_eq.mpr rfl
  rw [hχ]
  simp only [s, q9SignedWeight, Complex.ofReal_mul, packet7C3ComplexOutgoingDensity_real,
    packet9InitialDensity, div_eq_mul_inv, mul_inv_rev]
  ring

variable (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
  (t : NativeUVC3TopDilation) (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool)

theorem q9MarkedZeroOrder {p : ℂ}
    (hp : ViaUV D 0 (seedOrder D g c t
      (fun i => (α i, JetMultiIndex.zero)) col (.inl 0) 0 Set.univ) p) :
    p = ∑ b : Bool, c (col 0) b * q9MarkedBare D g b α := by
  refine tendsto_nhds_unique hp.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [dite_eq_left hL]
  symm
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr fun M => ?_
  rw [q9MarkedSeedOrderUnfold]
  apply Finset.sum_congr rfl
  intro b _
  rw [nativeUVC3TopCoefficient_freeOneSource_mass, q9MarkedBare,
    selectedMarkedUVPositionSeed_contact_mass]
  simp only [q9SignedWeight, pow_zero, one_mul]
  ring

theorem q9MarkedSeedHasSum (V : State) (hs : RestoredSeed D g c (V 0)) :
    HasSum (fun r => ∑ b : Bool, c (col 0) b * q9MarkedPositive D g b α r)
      ((V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ -
        ∑ b : Bool, c (col 0) b * q9MarkedBare D g b α) := by
  obtain ⟨_, top, _, h⟩ := hs
  obtain ⟨A, _, hA⟩ := h 2 1 even_two (by decide) (by decide)
    (fun i => (α i, JetMultiIndex.zero)) col
  obtain ⟨ha, hsum⟩ := hA Set.univ MeasurableSet.univ
  have hh := (hasSum_nat_add_iff' 1).mpr hsum
  rw [Finset.sum_range_one, q9MarkedZeroOrder D g c top col α (ha 0)] at hh
  exact hh.congr_fun fun r => (q9MarkedSuccOrder D g c top col α r (ha (r + 1))).symm

theorem q9MarkedSignedCriterion (V : State) (hs : RestoredSeed D g c (V 0))
    (p : Slots 2 1 → Plane) (hd : nativeDivisor D g 0 ≠ 0) :
    receiverLocalAction D (prepared D g 0 (V 0)) col α p =
        receiverAction D (receiverContact D g c 0) col α p ↔
    HasSum (fun r => ∑ b : Bool, c (col 0) b * q9MarkedPositive D g b α r)
      (nativeDivisor D g 0 / 2 * receiverAction D (receiverContact D g c 0) col α p -
        ∑ b : Bool, c (col 0) b * q9MarkedBare D g b α) := by
  have he : receiverLocalAction D (prepared D g 0 (V 0)) col α p =
      (nativeDivisor D g 0)⁻¹ * receiverLocalAction D (V 0) col α p := by
    rw [q9MarkedLoc, q9MarkedLoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [prepared, nativeDivisor_eq_one_add_stepRatio, smul_eq_mul, mul_left_comm]
  rw [he, q9MarkedLoc_eq_twoCanonicalSeedMass D g c V hs]
  have hh := q9MarkedSeedHasSum D g c col α V hs
  constructor
  · intro e
    have h : (V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ =
        nativeDivisor D g 0 / 2 * receiverAction D (receiverContact D g c 0) col α p := by
      rw [← e]
      field_simp
    rwa [← h]
  · intro h
    rw [sub_left_inj.mp (hh.unique h)]
    field_simp

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
