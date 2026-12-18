-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNorm
import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import Mathlib.Tactic

/-! # Moving from joint source masses to fixed-source shell rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem shell_fixedSources_diameter_eq {m n : ℕ}
    (x : Fin n → ℤ × ℤ) (z : Fin m → ℤ × ℤ) :
    (jetPositionDiameter (Fin.append z x) : ℝ) =
      Metric.diam (Set.range (rgIntegerDisplacement ∘ x) ∪
        Set.range (rgIntegerDisplacement ∘ z)) := by
  rw [jetKernelOneStep_diameter_eq_range]
  congr 1
  ext u
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Or.inr ⟨k, by simp [Function.comp_def]⟩
    · exact Or.inl ⟨k, by simp [Function.comp_def]⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.natAdd m j, by simp [Function.comp_def]⟩
    · exact ⟨Fin.castAdd n j, by simp [Function.comp_def]⟩

/-- A joint weighted relative-position majorant for the running child
controls its full absolute fermion mass at every fixed nonempty tuple
of physical sources. Translate all fields and source labels by the
field pivot. The translate is recovered from one fixed source, so
this is an injection even when sources repeat. No volume factor or
multiplicity factor enters (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_fixedSourceMass_le_of_relative
    {m n : ℕ} (pivot : Fin n) (mark : Fin m) (src : Fin m → ℤ × ℤ)
    (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → (Fin m → ℤ × ℤ) → ℂ)
    (hK : ∀ α x y t, ‖K α (fun i => x i + t) (fun i => y i + t)‖ = ‖K α x y‖)
    (κ s : ℝ) :
    let X := Fin n → JetLeg × (ℤ × ℤ)
    let Y := {y : X // (y pivot).2 = 0} × (Fin m → ℤ × ℤ)
    let rel (p : Y) :=
      ‖K (fun i => (p.1.val i).1) (fun i => (p.1.val i).2) p.2‖ *
        Real.exp (κ * Real.sqrt (s *
          Metric.diam (Set.range (fun i => rgIntegerDisplacement (p.1.val i).2) ∪
            Set.range (fun i => rgIntegerDisplacement (p.2 i)))))
    let abs (x : X) :=
      ‖K (fun i => (x i).1) (fun i => (x i).2) src‖ *
        jetPositionWeight κ s (Fin.append src (fun i => (x i).2))
    Summable rel → Summable abs ∧ (∑' x, abs x) ≤ ∑' p, rel p := by
  intro X Y rel abs hrel
  let F (x : X) : Y :=
    (⟨fun i => ((x i).1, (x i).2 - (x pivot).2), sub_self _⟩,
      fun i => src i - (x pivot).2)
  have hF : Function.Injective F := by
    intro x y h
    have hshift : (x pivot).2 = (y pivot).2 :=
      sub_right_inj.mp (congrFun (congrArg Prod.snd h) mark)
    funext i
    have hrel := congrFun (congrArg (Subtype.val ∘ Prod.fst) h) i
    change ((x i).1, (x i).2 - (x pivot).2) = ((y i).1, (y i).2 - (y pivot).2) at hrel
    have hlabel := congrArg (fun p : JetLeg × (ℤ × ℤ) => p.1) hrel
    refine Prod.ext hlabel ?_
    have hh := congrArg Prod.snd hrel
    change (x i).2 - (x pivot).2 = (y i).2 - (y pivot).2 at hh
    rw [hshift] at hh
    exact sub_left_inj.mp hh
  have he (x : X) : rel (F x) = abs x := by
    let t := (x pivot).2
    have hcoeff := hK (fun i => (x i).1) (fun i => (x i).2) src (-t)
    dsimp only [rel, F, abs]
    rw [show ‖K (fun i => (x i).1) (fun i => (x i).2 - t) (fun i => src i - t)‖ =
      ‖K (fun i => (x i).1) (fun i => (x i).2) src‖ from by simpa only [sub_eq_add_neg] using hcoeff]
    congr 1
    have hd := shell_fixedSources_diameter_eq
      (fun i => (x i).2 - (x pivot).2) (fun i => src i - (x pivot).2)
    simp only [Function.comp_def] at hd
    rw [← hd]
    change jetPositionWeight κ s
      (Fin.append (fun i => src i - t) (fun i => (x i).2 - t)) = _
    have h : Fin.append (fun i => src i - t) (fun i => (x i).2 - t) =
        fun i => Fin.append src (fun j => (x j).2) i + -t := by
      funext i
      exact Fin.addCases (fun a => by simp [sub_eq_add_neg])
        (fun b => by simp [sub_eq_add_neg]) i
    rw [h, jetPositionWeight, jetPositionDiameter_translate]
    rfl
  exact ⟨(hrel.comp_injective hF).congr he,
    (tsum_congr (fun x => (he x).symm)).trans_le
      (tsum_comp_le_tsum_of_inj hrel (fun p => by dsimp only [rel]; positivity) hF)⟩

end TiltedIsing.Impl.Transfer

end
