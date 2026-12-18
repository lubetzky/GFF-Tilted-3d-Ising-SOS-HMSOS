-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumSlice
public import TiltedIsing.Impl.RG.JetKernelOneStepWickUnpinnedMass
import Mathlib.Tactic

/-! # The signed full Wick matching in marked low tests -/

public section
open Classical
open scoped ContDiff BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- A complete connected Wick matching, with its signed external
test, equals the marked family sum for that matching. -/
theorem jetWickDatumMatching_tsum_eq_lowForm
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} (hR : R ≤ Real.pi)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellSlicesAt R (fun v => jetShellInverseDensity 1 (F v)))
    {n : ℕ} (d : JetKernelOneStepColorDatum s) (hd : d.external = n + 2)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue (Fin.cast hd.symm 0) l x‖))
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀)
    (hpin : ∀ T : ℝ, 0 ≤ T →
      Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
        (v (Fin.natAdd (d.pairs + d.pairs) (Fin.cast hd.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family
          (jetKernelOneStepShellPairing (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
          (jetKernelOneStepMaskedInput d.family d.mask K) T (fun _ _ => 1) v.val)) :
    let f := fun w => jetShellInverseDensity 1 (F w)
    let g := jetKernelOneStepShellPairing (jetShellMultiplierJets f)
    ((∑' v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ),
      jetWickMatchingTerm d.family g (jetKernelOneStepMaskedInput d.family d.mask K) σ v *
        ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
          (v (Fin.natAdd (d.pairs + d.pairs) j)).2) =
    (Nat.factorial (d.degree i + 2) : ℂ) *
      ∑' u, jetWickDatumCoefficient f d i K φ π σ u *
        (K i).lowForm (d.degree i) (jetWickDatumSlice slices d i φ π σ u)) ∧
      Summable (fun u => ‖jetWickDatumCoefficient f d i K φ π σ u *
        (K i).lowForm (d.degree i) (jetWickDatumSlice slices d i φ π σ u)‖) := by
  intro f g
  let a := d.family
  let U := jetKernelOneStepMaskedInput a d.mask K
  let V := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
  let Z := jetWickSiteIndex a i σ
  let L (v : V) (k : Fin d.pairs) := jetWickSiteRow slices φ a i π σ v k
  let G (v : V) := jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))
  let X (v : V) := ∏ j : Fin d.external, φ.jetValue (π j)
    (v (Fin.natAdd (d.pairs + d.pairs) j)).1 (v (Fin.natAdd (d.pairs + d.pairs) j)).2
  let M (v : V) := jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v
  letI : Nonempty (Fin s) := ⟨⟨0, d.arity_pos⟩⟩
  obtain ⟨B, hB, hbound⟩ := jetWickSiteRow_split_mass_le f slices hG1
  let T := 1 + B + C₀
  have hT : 0 < T := by positivity
  have hBT : B ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hCT : C₀ ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hGG (v : V) (b w : Fin d.pairs) : ‖G v b w‖ ≤ T ^ 2 :=
    (hcov _ _).trans hCT
  have hrow (v : V) (k : Fin d.pairs) :=
    jetWickSiteRow_hasSum hR F hF hz hsupp hG1 slices φ a i π σ v k
  have hL₁ (v : V) (k : Fin d.pairs) : Summable (fun z => ‖L v k z‖) := (hrow v k).1
  have hL₂ (v : V) (k : Fin d.pairs) : HasSum (L v k) (G v (σ k) k) := (hrow v k).2.1
  have hL₃ (v : V) (k : Fin d.pairs) (he : a.blackVertex (σ k) = a.whiteVertex k) :
      (∑' z, ‖L v k z‖) ≤ T ^ 2 := by
    by_cases hh : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
    · exact (hbound φ a i π σ v k hh.1 hh.2).trans hBT
    · rw [(hrow v k).2.2 hh]
      exact hGG v (σ k) k
  have hL₄ (v : V) (k : Fin d.pairs) (hne : a.blackVertex (σ k) ≠ a.whiteVertex k) :
      (∑' z, ‖L v k z‖) = ‖G v (σ k) k‖ :=
    (hrow v k).2.2 (fun h => hne (h.1.trans h.2.symm))
  have heven (j : Fin s) : Even (a.words j).length := (d.length j).symm ▸ d.even j
  have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
  have hM : Summable (fun v => ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T) := by
    have hp := hpin T hT.le
    have hw : ∀ v : V, ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T =
        ‖X v‖ * jetKernelOneStepCompleteMajorant a g U T (fun _ _ => 1) v := by
      intro v
      change ‖jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v‖ *
        jetKernelOneStepWickMajorant a (G v) T =
        ‖X v‖ * (1 * ‖jetKernelOneStepInputProduct a U v‖ * jetKernelOneStepWickMajorant a (G v) T)
      rw [norm_mul, norm_mul, hsign, mul_one, one_mul, mul_comm _ ‖X v‖]
      exact mul_assoc _ _ _
    simp_rw [hw]
    -- Transport the full low-family test and its anchor through the exact output degree.
    change Summable (fun v : V => _)
    have hs := jetWickMajorant_permutedLowForm_summable_of_degree a
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f))
      d.mask K T hT.le hd φ hφ π hp
    exact hs
  have hs := jetWick_split_sites_joint_summable a heven σ hconn Z G M T hT hGG L
    hL₁ hL₃ hL₄ hM
  have he := jetWick_split_matching_tsum a heven σ hconn Z G M T hT hGG L
    hL₁ hL₂ hL₃ hL₄ hM
  have hbefore (v : V) :
      jetWickMatchingTerm a g U σ v * X v = M v * ∏ k, G v (σ k) k := by
    have hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ := hconn
    erw [jetWickMatchingTerm, ite_eq_left hc]
    change jetKernelOneStepInputProduct a U v *
      ((Equiv.Perm.sign σ : ℂ) * ∏ k, G v (σ k) k) * X v =
      (jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v) *
        ∏ k, G v (σ k) k
    ring
  have hafter (v : V × ((k : Fin d.pairs) → Z k)) :
      M v.1 * (∏ k, L v.1 k (v.2 k)) = jetWickDatumIntegrand slices d i K φ π σ v.1 v.2 := by
    change (jetKernelOneStepInputProduct a U v.1 * (Equiv.Perm.sign σ : ℂ) * X v.1) *
      (∏ k, L v.1 k (v.2 k)) =
      jetKernelOneStepInputProduct a U v.1 *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k, L v.1 k (v.2 k)) * X v.1
    ring
  have hnorm : Summable (fun v : V × ((k : Fin d.pairs) → Z k) =>
      ‖jetWickDatumIntegrand slices d i K φ π σ v.1 v.2‖) :=
    hs.congr (fun v => congrArg norm (hafter v))
  refine ⟨?_, jetWickDatumIntegrand_summable_lowForm slices d i K φ π σ hnorm⟩
  change (∑' v : V, jetWickMatchingTerm a g U σ v * X v) = _
  calc
    _ = ∑' v : V, M v * ∏ k, G v (σ k) k := tsum_congr hbefore
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), M v.1 * ∏ k, L v.1 k (v.2 k) := he
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), jetWickDatumIntegrand slices d i K φ π σ v.1 v.2 :=
      tsum_congr hafter
    _ = _ := jetWickDatumIntegrand_tsum_eq_lowForm slices d i K φ π σ hnorm

end TiltedIsing.Impl.RG
