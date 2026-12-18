-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstPairTest
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWeightedDisc
import TiltedIsing.Impl.RG.RouteBProjectedLocalExchange
import TiltedIsing.Impl.RG.RouteBProjectedMarkedSectorMass

/-! # Joint position mass of the prepared profile inputs -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal

private theorem profilePositionMass_of_jetSlices {I : Type*} {n : ℕ}
    (U : I → Raw)
    (h : ∀ a : Fin n → JetLeg, Summable (fun z : I × (Fin n → Pt) => ‖U z.1 n a z.2‖)) :
    Summable (fun z : I × (Fin n → JetLeg × Pt) =>
      ‖U z.1 n (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) := by
  classical
  let f (z : (Fin n → JetLeg) × (I × (Fin n → Pt))) := ‖U z.2.1 n z.1 z.2.2‖
  have hf : Summable f := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    ⟨h, Summable.of_finite⟩
  let pack (z : I × (Fin n → JetLeg × Pt)) := (Prod.fst ∘ z.2, z.1, Prod.snd ∘ z.2)
  have hPack : Function.Injective pack := by
    intro v w eq
    refine Prod.ext (congrArg (fun t => t.2.1) eq) (funext fun k => ?_)
    exact Prod.ext (congrFun (congrArg Prod.fst eq) k) (congrFun (congrArg (fun t => t.2.2) eq) k)
  exact hf.comp_injective hPack

/-- At each degree, the origin disc bound pays the absolute singleton
row jointly in the profile anchor, field positions and field jets. -/
theorem packet8RouteB_singletonProfile_positionMass_of_discMass
    {p : Fin 2 → ℝ × ℝ} {U : SourceWord → Raw}
    (hCov : PhysicalT2SourceCovariant p U) (t : Fin 3)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hDisc : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ b s 0 z * ‖U [(0,t)] z.1 z.2.1 z.2.2‖))
    (A : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (n : ℕ) :
    Summable (fun z : Pt × (Fin n → JetLeg × Pt) =>
      ‖A z.1 * U [(z.1,t)] n (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) := by
  apply profilePositionMass_of_jetSlices (fun u k a x => A u * U [(u,t)] k a x)
  intro a
  let f (x : Fin n → Pt) : HmsosSampledSourceCoefficient := ⟨n, a, x⟩
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sigma.mk.inj h).2.eq
  let c := ((b * Real.sqrt s) ^ n / (n.factorial : ℝ)) * s ^ jetWordOrder a * (s ^ 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hOrigin : Summable (fun x => ‖U [(0,t)] n a x‖) := by
    apply (summable_mul_left_iff hc.ne').mp
    refine (hDisc.comp_injective hf).of_nonneg_of_le (fun x => by positivity) ?_
    intro x
    change c * ‖U [(0,t)] n a x‖ ≤
      hmsosSampledSourceDiscWeight κ b s 0 (f x) * ‖U [(0,t)] n a x‖
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, f, c, mul_assoc]
    have hw : 1 ≤ jetPositionWeight κ s (Fin.cons 0 x) :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    gcongr
    exact le_mul_of_one_le_right (by positivity) hw
  have hJoint := packet8RouteB_joint_translated_majorant (fun z : Pt => fun _ => anchor (z,t))
    (fun z => ‖A z‖) (fun x => ‖U [(0,t)] n a x‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hA hOrigin
  refine hJoint.congr (fun z => ?_)
  have he : physicalT2ShiftEdge (anchor (z.1,t)) (0,t) = (z.1,t) := by
    rw [routeB_source_anchor_coord]
    simp [physicalT2ShiftEdge, selectedPatchFourierCoord]
  have h := hCov.norm_translate (anchor (z.1,t)) [(0,t)] n a
    (fun i => z.2 i - anchor (z.1,t))
  change ‖A z.1‖ * ‖U [(0,t)] n a (fun i => z.2 i - anchor (z.1,t))‖ =
    ‖A z.1 * U [(z.1,t)] n a z.2‖
  simpa only [norm_mul, List.map_cons, List.map_nil, he, sub_add_cancel] using
    congrArg (fun b : ℝ => ‖A z.1‖ * b) h.symm

/-- The reusable predecessor envelope pays the pair child jointly in
both profile anchors, all field positions and all jets at its degree. -/
theorem packet8RouteB_pairProfile_positionMass_of_preparedEnvelope
    {p : Fin 2 → ℝ × ℝ} {U : SourceWord → Raw}
    (hCov : PhysicalT2SourceCovariant p U) (c : Fin 2 → Fin 3)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    {L : ENNReal} (hL : L < ⊤)
    (hEnv : Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let v := r.atAnchor u
      r.weight κ b s s u * ‖U v.word v.degree v.legs v.positions‖ₑ) L)
    (A B : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (hB : Summable (fun z => ‖B z‖))
    (n : ℕ) :
    Summable (fun z : (Pt × Pt) × (Fin (n + 2) → JetLeg × Pt) =>
      ‖(A z.1.1 * B z.1.2) *
        U [(z.1.1,c 0),(z.1.2,c 1)] (n + 2) (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) := by
  apply profilePositionMass_of_jetSlices
    (fun (u : Pt × Pt) k a x => (A u.1 * B u.2) * U [(u.1,c 0),(u.2,c 1)] k a x)
  intro a
  have hOrigin := packet8RouteB_pair_origin_mass_of_preparedEnvelope U c hκ hb hs hL hEnv n a
  exact (packet8RouteB_pair_smear_mass hCov A B hA (tsum_nonneg fun _ => norm_nonneg _)
    (fun v => hB.le_tsum v fun _ _ => norm_nonneg _) c a hOrigin).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
