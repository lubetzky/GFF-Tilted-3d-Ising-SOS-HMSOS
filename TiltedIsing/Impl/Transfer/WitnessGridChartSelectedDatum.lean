-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
public import TiltedIsing.Impl.Transfer.WitnessGridChartDatumMass
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalDatumReadout
import Mathlib.Tactic

/-! # A selected planar contraction in the alternating quotient chart -/

public section
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem encodeSelectedRow_decode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cGram : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (r q : ℕ)
    {m : ℕ} (hn : 2 ≤ m) (n : ℕ) (hd : m = n + 2)
    (F : (Fin m → JetLeg) → (Fin m → Q[Γ]) → ℂ) :
    finiteVolumeJetChartDecode Γ κ ρ (s / 2)
      (finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ r q hn F) =
      finiteVolumeJetRowsOfDegree Γ n
        (fun a x => finiteVolumeBBFOutputFactor Γ τ ρ s cGram ζ r q n a x *
          F (a ∘ Fin.cast hd) ((Fin.cons 0 x) ∘ Fin.cast hd)) := by
  subst m
  rw [show finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ r q hn F =
      finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (by positivity) n
        (fun a x => finiteVolumeBBFOutputFactor Γ τ ρ s cGram ζ r q n a x *
          F a (Fin.cons 0 x)) from rfl, finiteVolumeJetChartOfDegree_decode]
  simp only [Fin.cast_refl, Function.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The selected winding comparison uses an ordered chart on its
planar side. Its exterior projection is the periodized canonical datum,
including the perturbative factorial and the field normalization. -/
theorem witnessGridChartAlternating_selectedDatum_of_summable
    (D : AdaptedInfraredCutoffData) {r n : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (hd : d.external = n + 2) (V : Fin (r + 1) → JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram)
    (ζ : ℂ) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    let H := sourceRGShellPairing D g
    let K := jetKernelOneStepMaskedInput d.family d.mask V
    let F (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → ℤ × ℤ) :=
      (∏ j, χ (a j) (z j)) *
        jetKernelOneStepNormalizedContraction d.family H.value K (a ∘ Fin.cast hd)
          (z ∘ Fin.cast hd)
    (∀ a (x : Fin (n + 1) → Q[Γ]),
      Summable (fun z : {z : Fin (n + 1) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} =>
        F a (Fin.cons 0 z.val))) →
    let B := ((JetKernel.oneStepColorContraction H (r + 1) d V).smul
      (((r + 1).factorial : ℂ)⁻¹)).normalize ζ
    ∀ (hτ : ∀ w x, ‖τ w x‖ = 1)
      (hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1) (hB : B.FiniteAt κ ρ (s / 2)),
    let P := finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ r d.pairs d.nonconstant
      (finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) (n := d.external)
        d.family ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩ (d.liftedInput V τ ρ s)
        (finiteVolumeBBFLiftedUnitPairing D τ g s cGram))
    witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ (by positivity) P =
      B.periodizedChart Γ phase hphase κ ρ (s / 2) hκ hρ (by positivity) hB := by
  intro τ χ phase H K F hsum B hτ hphase hB P
  have hhalf : 0 < s / 2 := by positivity
  let A := witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ hhalf
  let C := B.periodizedChart Γ phase hphase κ ρ (s / 2) hκ hρ hhalf hB
  have hrow := d.periodizedSelected_alternating_eq_canonical D hd V Γ θ g ρ s cGram hρ hs hc ζ hsum
  have hdecode := (B.periodizedChart_norm_le Γ phase hphase κ ρ (s / 2) hκ hρ hhalf hB).1
  have he : finiteVolumeJetChartDecode Γ κ ρ (s / 2) (A P) =
      finiteVolumeJetChartDecode Γ κ ρ (s / 2) C := by
    unfold A C
    rw [witnessGridChartAlternating_decode, hdecode]
    let L := finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) (n := d.external)
      d.family (Fin.cast hd.symm 0) (d.liftedInput V τ ρ s)
      (finiteVolumeBBFLiftedUnitPairing D τ g s cGram)
    have hpin : (⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩ :
        Fin d.external) = Fin.cast hd.symm 0 := Fin.ext rfl
    have hP' : finiteVolumeJetChartDecode Γ κ ρ (s / 2) P = finiteVolumeJetRowsOfDegree Γ n
        (fun a x => finiteVolumeBBFOutputFactor Γ τ ρ s cGram ζ r d.pairs n a x *
          L (a ∘ Fin.cast hd) ((Fin.cons 0 x) ∘ Fin.cast hd)) := by
      dsimp only [P]
      rw [hpin]
      exact encodeSelectedRow_decode Γ τ κ ρ s cGram hρ hs ζ r d.pairs d.nonconstant n hd L
    rw [hP']
    funext k a x
    by_cases hk : n = k
    · subst k
      simpa only [finiteVolumeJetRowsOfDegree, dite_eq_left True.intro] using hrow a x
    · rw [finiteVolumeJetRowsOfDegree, dif_neg hk]
      simp only [finiteVolumeBBFAlternatingRow, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      symm
      unfold JetKernel.periodizedRelativeRow finiteVolumeRelativePeriodization
      have hzero (z : Fin (k + 2) → ℤ × ℤ) : B.value (k + 2) a z = 0 := by
        have hne : d.external ≠ k + 2 := fun h => hk (by omega)
        have ho : (JetKernel.oneStepColorContraction H (r + 1) d V).value (k + 2) a z = 0 := by
          unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
          simp only [JetKernel.oneStepSector]
          exact dite_eq_right (Ne.symm hne)
        change ζ⁻¹ ^ ((k + 2) / 2) *
          ((((r + 1).factorial : ℂ)⁻¹) * (JetKernel.oneStepColorContraction H (r + 1) d V).value (k + 2) a z) = 0
        rw [ho, mul_zero, mul_zero]
      simp only [hzero, mul_zero, tsum_zero]
  apply lp.ext
  funext i
  obtain ⟨k, a, x⟩ := i
  have hv := congrFun (congrFun (congrFun he k) a) x
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr
    (finiteVolumeJetChartWeight_pos Γ κ ρ (s / 2) hρ hhalf ⟨k, a, x⟩).ne')).mp hv

end TiltedIsing.Impl.Transfer
