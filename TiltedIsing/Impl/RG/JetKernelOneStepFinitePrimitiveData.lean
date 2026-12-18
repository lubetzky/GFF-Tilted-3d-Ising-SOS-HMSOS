-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Complete primitive data from finite actual input norms
 Input summability and bounds are discharged by
`FiniteAt`; only primitive shell/Gram bounds and occurrence identities
remain among the hypotheses. No contracted-kernel bound is assumed.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The primitive norm datum for the actual color-masked, jet-rescaled,
complete-input-scaled kernels. Its input series and exact real masses
are consequences of the original concrete input norms. -/
@[expose] noncomputable def jetKernelOneStepFinitePrimitiveData
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (d e : Fin (r + 1) → ℕ)
    (hlen : ∀ i, (a.words i).length = d i + 2)
    (heven : ∀ i, Even (a.words i).length)
    (hret : n = ∑ i, e i)
    (hcap : ∀ i, Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim a.blackVertex a.whiteVertex j = i} = d i + 2 - e i)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ ρ s lam : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ lam / s ^ 2)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (c : Fin (r + 1) → ℂ)
    (pin : Fin n) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin) :
    let mass := fun i => ((s ^ 2)⁻¹ * ‖c i‖) *
      ((K i).maskedDegreeNorm κ s (d i)
        (fun α => mask i (fun j => α (Fin.cast (hlen i) j)))).toReal
    JetKernelOneStepNormData JetLeg (ℤ × ℤ) H (fun i => d i + 2) e mass lam := by
  dsimp only
  let mass := fun i => ((s ^ 2)⁻¹ * ‖c i‖) *
    ((K i).maskedDegreeNorm κ s (d i)
      (fun α => mask i (fun j => α (Fin.cast (hlen i) j)))).toReal
  let K' := fun i => ((K i).rescaleJets s).smul (c i)
  apply jetKernelOneStepPrimitiveData a (fun i => d i + 2) e mass hlen heven hret hcap
    g ht A B hg hA hB κ s lam hκ hs hgs hgl mask K' pin root pivot hpin
  · intro i
    have hh := (hK i).masked_joint_of_length hρ hs (a.words i).length (d i)
      (hlen i) (pivot i) (c i) (mask i)
    simpa only [jetKernelOneStepMaskedInput, K', JetKernel.smul] using hh.1
  · intro i
    have hh := (hK i).masked_joint_of_length hρ hs (a.words i).length (d i)
      (hlen i) (pivot i) (c i) (mask i)
    have heq := hh.2
    change (∑' y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0},
      ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
        ‖if mask i (fun j => (y.val j).1) then c i * ((K i).rescaleJets s).value
          (a.words i).length (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖) ≤ _
    have hfac : (a.words i).length.factorial = (d i + 2).factorial :=
      congrArg Nat.factorial (hlen i)
    rw [heq, hfac]
    dsimp only [mass]
    apply le_of_eq
    ring

end TiltedIsing.Impl.RG
