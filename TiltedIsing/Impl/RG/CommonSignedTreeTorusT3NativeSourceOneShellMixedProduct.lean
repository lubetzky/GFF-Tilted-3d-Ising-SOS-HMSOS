-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedChild

import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # Lift sum of the actual mixed BBF child product -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- For a selected datum, the actual mixed quotient input product sums over
absolute sourced lifts and relative bulk lifts at the specified pivots. -/
theorem JetKernelOneStepColorDatum.mixedInputProduct_hasSum_of_periodization
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (V : Fin r → JetKernel p) (hV : ∀ i, (V i).FiniteAt κ ρ s)
    (m : Fin r → ℕ) (e : (i : Fin r) → Fin (m i) → ℤ × ℤ)
    (F : Fin r → PlanarSourcedJetRows) (v : Fin r → SourcedJetChart Γ)
    (hF : ∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 κ ρ s < ⊤)
    (pivot : (i : Fin r) → Fin (d.family.words i).length) 
    (w : Fin (d.pairs + d.pairs + d.external) → JetLeg × Q[Γ]) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) :=
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    (∀ i, m i ≠ 0 → sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 κ ρ s (v i) = fun n a x =>
      (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
        planarSourcedPeriodization Γ
          (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype) (F i) n a x) →
    let U := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let child i := if m i = 0 then SourcedBBFChild.bulk (U i)
      else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (v i)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i
      else d.liftedSourcedInput (F i) χ ρ s i
    let Kq i := (child i).kernel τ κ s (d.degree i) (d.color i) (d.length i)
    let base i := infraredTorusImageEquiv Γ ((w ((d.family.words i).get (pivot i))).2, 0)
    let K₀ i β x := if m i = 0 ∧ x (pivot i) ≠ base i then 0 else K i β x
    let f (z : SourcedWordFiber Γ w) := jetKernelOneStepInputProduct d.family K₀ z.val
    Summable (fun z => ‖f z‖) ∧ HasSum f (jetKernelOneStepInputProduct d.family Kq w) := by
  intro τ χ phase hphase hv U child K Kq base K₀ f
  have hχ (a : JetLeg) (y : ℤ × ℤ) : ‖χ a y‖ = 1 := by
    dsimp only [χ]
    split_ifs
    · rw [AddChar.inv_apply', norm_inv, finiteVolumeBBFFlavorTwist_norm_eq_one p θ hθ, inv_one]
    · exact finiteVolumeBBFFlavorTwist_norm_eq_one p θ hθ _ _
  refine sourcedMixedInputProduct_hasSum_of_rows Γ d.family K Kq m pivot ?_ ?_ ?_ w
  · intro i hi β y t
    simpa only [K, ite_eq_left hi] using d.liftedInput_translate V θ ρ s i β y t
  · intro i hi β u
    simpa only [K, Kq, child, ite_eq_left hi, SourcedBBFChild.kernel,
      SourcedBBFChild.input, JetKernelOneStepColorDatum.quotientInput] using
      d.quotientInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV i β u (pivot i) hphase
  · intro i hi β u
    simpa only [K, Kq, child, ite_eq_right hi] using
      d.sourcedChild_hasSum_of_gaugedPeriodization i Γ (fun j => (e i j : Q[Γ])) (F i) (v i) τ χ hχ
        κ ρ s hρ hs (hv i hi) β u (planarSourcedJetRow_summable_of_norm_lt_top (e i) (F i) 2 κ ρ s
          hκ hρ hs (hF i hi) (d.degree i) _)

end TiltedIsing.Impl.RG
