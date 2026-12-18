-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.RG.JetKernelLowForm
import all TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
import Mathlib.Tactic

/-! # Absolute low-test mass on the canonical root addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open Classical TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem lowForm_sectorMass_bound {I : Type} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) {κ b s R : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ b s) < ⊤)
    (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    Summable (fun i => ‖(K i).lowForm n φ‖) := by
  let f (a : Fin (n + 2) → JetLeg) (i : I) (x : Fin (n + 2) → ℤ × ℤ) :=
    (K i).value (n + 2) a x * ∏ k, φ.jetValue k (a k) (x k)
  have h (a : Fin (n + 2) → JetLeg) :
      Summable (fun ix : I × (Fin (n + 2) → ℤ × ℤ) => ‖f a ix.1 ix.2‖) :=
    joint_lowForm_sector_summable K hκ hb hs hK n φ hφ a
  have houter (a : Fin (n + 2) → JetLeg) :
      Summable (fun i => ∑' x, ‖f a i x‖) := (h a).prod
  have hinner (a : Fin (n + 2) → JetLeg) (i : I) :
      Summable (fun x => ‖f a i x‖) := (h a).prod_factor i
  let N : ℝ := ‖((Nat.factorial (n + 2) : ℂ)⁻¹)‖
  have hsum : Summable (fun i => ∑ a, ∑' x, ‖f a i x‖) :=
    summable_sum (s := Finset.univ) fun a _ => houter a
  refine (hsum.mul_left N).of_nonneg_of_le (fun i => norm_nonneg _) ?_
  intro i
  unfold JetKernel.lowForm
  change ‖(Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ a, ∑' x, f a i x‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun a _ => norm_tsum_le_tsum_norm (hinner a i)

/-- The raw root mass bounds the absolute values of the canonical
tests themselves. The tested sum is the actual untrimmed successor
on this same prefix. -/
theorem preparedParentCanonicalTest_hasSum_of_rootMass
    (D : KernelChart) (W : RenormalizedQuasiparticleInteraction)
    (hp : W.fermiPoint = D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j n : ℕ) {κ b ε δ C R : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < infraredScale D.shell (j + 1))
    (item3 : D.item3At W hp h κ b ε δ C j)
    (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    let V : JetKernel D.p := hp ▸ W.toJetKernel
    let H : Hist j := fun i => h i.val
    let out := D.rootOut V h j
    let B := D.step H (D.prescribed V h j)
    (∑' i, (out.term i).normAt κ b (infraredScale D.shell (j + 1))) < ⊤ →
    Summable (fun i => ‖(out.term i).lowForm n φ‖) ∧
      HasSum (fun i => (out.term i).lowForm n φ) (B.lowForm n φ) := by
  intro V H out B hMass
  have hnorm := lowForm_sectorMass_bound out.term hκ hb hs hMass n φ hφ
  refine ⟨hnorm, ?_⟩
  have he : JetKernel.tsum out.term = B := by
    apply JetKernel.ext_value
    funext m a x
    exact (item3.1 m a x).tsum_eq
  rw [← he, JetKernel.lowForm_tsum_of_norms _ hκ hb hs hMass n φ hφ]
  exact hnorm.of_norm.hasSum

end TiltedIsing.Impl.Reference.GMT17NativeShell
