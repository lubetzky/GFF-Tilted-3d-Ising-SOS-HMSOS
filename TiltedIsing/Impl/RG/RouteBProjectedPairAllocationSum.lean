-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.RouteBProjectedPairStep

/-! # Collecting the labelled allocations of a two-source colour contribution -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Collect the finite sum of label assignments in the native allocator.
Their factorial factors are independent of the two anchors and stay
inside the signed comparison. -/
theorem routeB_pairAllocate_smeared_tested_eq
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (U V : SourceWord → Raw)
    (A B : Pt → ℂ) (c : Fin 2 → Fin 3) (S : Set ℂ)
    (hAlign : ∀ owner : Fin 2 → Fin r,
      let row (W : SourceWord → Raw) (z : Pt × Pt) : Raw := fun n a x =>
        (A z.1 * B z.2) * sourceRGRawColorContraction g r d
          (fun i => W (subword [(z.1,c 0),(z.2,c 1)] owner i)) n a x
      let smear (W : SourceWord → Raw) : Raw := fun n a x => ∑' z, row W z n a x
      (∀ W ∈ ({U,V} : Set _), ∀ a : Fin d.external → JetLeg,
        Summable (fun z : (Fin d.external → Pt) × (Pt × Pt) =>
          ‖row W z.2 d.external a z.1‖)) ∧
      RouteBTestedEq Real.pi S d.external (smear U) (smear V)) :
    let F (W : SourceWord → Raw) : Raw :=
      routeBSmear₂ A B c (fun w n a x =>
        allocate w W (fun K => sourceRGRawColorContraction g r d K n a x))
    RouteBTestedEq Real.pi S d.external (F U) (F V) := by
  classical
  intro F φ hφ
  let O := Fin 2 → Fin r
  let Z := Pt × Pt
  let Y := Fin d.external → Pt
  let factor (owner : O) : ℂ :=
    (Nat.factorial 2 : ℂ)⁻¹ * ∏ i, (((subword [(0,c 0),(0,c 1)] owner i).length.factorial : ℕ) : ℂ)
  let row (f : O) (W : SourceWord → Raw) (z : Z) : Raw := fun n a x =>
    (A z.1 * B z.2) * sourceRGRawColorContraction g r d
      (fun i => W (subword [(z.1,c 0),(z.2,c 1)] f i)) n a x
  let term (f : O) (W : SourceWord → Raw) : Raw := fun n a x => ∑' z, row f W z n a x
  let test (a : Fin d.external → JetLeg) (x : Y) := ∏ i, φ.jetValue i (a i) (x i)
  have hRaw (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
      (a : Fin d.external → JetLeg) (x : Y) :
      F W d.external a x = ∑ f, factor f * term f W d.external a x := by
    have hRow (f : O) : Summable (fun z : Z => factor f * row f W z d.external a x) :=
      ((((hAlign f).1 W hW a).prod_factor x).of_norm.mul_left (factor f))
    have hWeight (z : Z) (f : O) (i : Fin r) :
        (subword [(z.1,c 0),(z.2,c 1)] f i).length =
          (subword [(0,c 0),(0,c 1)] f i).length := by
      simp only [subword_pair_eq_owner_cases]
      split_ifs <;> rfl
    calc
      F W d.external a x = ∑' z, ∑ f : O, factor f * row f W z d.external a x := by
        unfold F routeBSmear₂
        apply tsum_congr
        intro z
        simp only [allocate, List.length_cons, List.length_nil, Nat.reduceAdd, row, factor,
          Finset.mul_sum, hWeight]
        apply Finset.sum_congr rfl
        intro f _
        ring
      _ = ∑ f, factor f * term f W d.external a x := by
        rw [Summable.tsum_finsetSum (fun f _ => hRow f)]
        simp only [tsum_mul_left, term]
  have hTested (f : O) := (hAlign f).2 φ hφ
  have hSum (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
      (hT : ∀ f : O, ∀ a, Summable (fun x => term f W d.external a x * test a x)) :
      (∀ a, Summable (fun x => F W d.external a x * test a x)) ∧
      (∑ a, ∑' x, F W d.external a x * test a x) =
        ∑ f, factor f * (∑ a, ∑' x, term f W d.external a x * test a x) := by
    have hRewrite (a : Fin d.external → JetLeg) (x : Y) :
        F W d.external a x * test a x =
          ∑ f, factor f * (term f W d.external a x * test a x) := by
      rw [hRaw W hW, Finset.sum_mul]
      simp only [mul_assoc]
    have hTerms (a : Fin d.external → JetLeg) (f : O) :
        Summable (fun x => factor f * (term f W d.external a x * test a x)) :=
      (hT f a).mul_left _
    refine ⟨fun a => (summable_sum (s := Finset.univ) (fun f _ => hTerms a f)).congr
      (fun x => (hRewrite a x).symm), ?_⟩
    simp_rw [hRewrite, Summable.tsum_finsetSum (fun f _ => hTerms _ f), tsum_mul_left]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hu : U ∈ ({U,V} : Set _) := Set.mem_insert _ _
  have hv : V ∈ ({U,V} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have h1 := hSum U hu (fun f => (hTested f).1)
  have h2 := hSum V hv (fun f => (hTested f).2.1)
  refine ⟨h1.1, h2.1, ?_⟩
  change (∑ a, ∑' x, F U d.external a x * test a x) =
    ∑ a, ∑' x, F V d.external a x * test a x
  rw [h1.2, h2.2]
  exact Finset.sum_congr rfl (fun f _ => congrArg (factor f * ·) (hTested f).2.2)

end TiltedIsing.Impl.RG.Packet3
