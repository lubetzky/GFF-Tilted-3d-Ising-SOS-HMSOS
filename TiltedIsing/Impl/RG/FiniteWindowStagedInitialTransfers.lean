-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity

/-! # The finite transfer mask of the stage-zero action -/

public section

open Filter TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Cutting a test to the transfers present in the UV carrier leaves the
actual source polynomial unchanged. On the periodic momentum grid the
multiplier is precisely the indicator of the finite transfer set. -/
theorem packet9StageZero_wardTransferMask (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    let P := packet7C3Parameters w.D
    let Φ := P.chart ∘ packet7C3WardPeriodicMode w.L
    let K := packet7C3WardTransferSet w.L w.M
    let M := fun p : ℝ × ℝ => if p ∈ K.image Φ then (1 : ℂ) else 0
    (∀ q, M (Φ q) = if q ∈ K then 1 else 0) ∧
    ∀ t : Fin m → ℂ, packet9PilotAmplitudeHistory w g J (fun i e => t i * M
      (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0 =
      W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) 0 t := by
  classical
  intro P Φ K M
  have hs : 2 * Real.pi / w.L ≠ 0 := (div_pos (by positivity) w.pos).ne'
  have hInjective : Function.Injective Φ := by
    intro p q h
    have h' := P.chartLinearEquiv.injective h
    change ((2 * Real.pi / w.L) * (p.1 : ℝ), (2 * Real.pi / w.L) * (p.2 : ℝ)) =
        ((2 * Real.pi / w.L) * (q.1 : ℝ), (2 * Real.pi / w.L) * (q.2 : ℝ)) at h'
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hs (congrArg Prod.fst h'))
      (by exact_mod_cast mul_left_cancel₀ hs (congrArg Prod.snd h'))
  have hMask (q : ℤ × ℤ) : M (Φ q) = if q ∈ K then 1 else 0 := by
    have hmem : Φ q ∈ K.image Φ ↔ q ∈ K := by
      constructor
      · rintro h
        obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
        exact hInjective he ▸ hp
      · intro h
        exact Finset.mem_image.mpr ⟨q, h, rfl⟩
    simp only [M, hmem]
  refine ⟨hMask, fun t => ?_⟩
  have hMode (e : PilotEntry w) : M
      (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val) = 1 := by
    let n := e.2.1.val - e.1.val
    have hn : n ∈ K :=
      Finset.mem_image.mpr ⟨(e.1.val, e.2.1.val),
        Finset.mem_product.mpr ⟨e.1.property, e.2.1.property⟩, rfl⟩
    have hp : P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val = Φ n := by
      simpa only [Φ, n, Function.comp_apply, packet7C3WardPeriodicMode, Prod.smul_mk, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub] using packet9_modeMomentum_sub P w.L e.1.val e.2.1.val
    rw [hp, hMask, if_pos hn]
  have ht : (fun i e => t i * M (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) =
      (fun i (_ : PilotEntry w) => t i) := by
    funext i e
    rw [hMode, mul_one]
  rw [ht]
  exact packet9PilotAmplitudeHistory_allModes_eq_W w g J 0 t

/-- At fixed positive period every finite set of periodic source transfers
is eventually present in the native UV grid. -/
theorem packet9WardTransferSet_eventually_contains (L : ℝ) (hL : 0 < L)
    (Q : Finset (ℤ × ℤ)) :
    ∀ᶠ M : ℕ in atTop, Q ⊆ packet7C3WardTransferSet L (M : ℤ) := by
  classical
  have hMode (q : ℤ × ℤ) : ∀ᶠ M : ℕ in atTop,
      q ∈ irModes (gmt20NativeUVRadius (M : ℤ)) L := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop
      (planeNorm (adaptedMode L q))] with M hM
    by_contra hn
    have hR : 0 < gmt20NativeUVRadius (M : ℤ) := by unfold gmt20NativeUVRadius; positivity
    have hBound := le_planeNorm_of_not_mem_irModes hR hL hn
    have hPow : (2 : ℝ)^M ≤ gmt20NativeUVRadius (M : ℤ) := by
      rw [gmt20NativeUVRadius, zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
      exact le_mul_of_one_le_right (by positivity) (by norm_num)
    exact hM.not_ge (hPow.trans hBound)
  have hQ : ∀ᶠ M : ℕ in atTop, ∀ q ∈ Q, q ∈ irModes (gmt20NativeUVRadius (M : ℤ)) L :=
    (Q.finite_toSet.eventually_all).mpr (fun q _ => hMode q)
  filter_upwards [hMode 0, hQ] with M h0 hM q hq
  exact Finset.mem_image.mpr ⟨(0,q), Finset.mem_product.mpr ⟨h0, hM q hq⟩, sub_zero _⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
