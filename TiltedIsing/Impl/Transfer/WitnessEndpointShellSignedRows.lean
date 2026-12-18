-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteSigned
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumLiftedRows
import Mathlib.Tactic

/-! # The signed comparison with physical ordinary rows and one marked row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The signed comparison for a quotient word uses the actual periodized
bulk chart at every ordinary vertex and the absolute insertion row at
its root. Only the marked fibre identity is supplied by the endpoint.
The bulk row identities and their absolute convergence follow from the
same twisted chart used by the ordinary shell (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientTree_sub_eq_absoluteLiftSum_of_periodizedRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Q[Γ])
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (base : Fin (r + 1) → ℤ × ℤ)
    (hbase : ∀ i, (base i : Q[Γ]) = (z ((a.words i).get (pivot i))).2)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, i ≠ root → Even (degree i + 2))
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < infraredScale D.shell k)
    (bulk : Fin (r + 1) → JetKernel p)
    (hbulk : ∀ i, (bulk i).FiniteAt κ ρ (infraredScale D.shell k))
    (marked : (Fin (a.words root).length → JetLeg × (ℤ × ℤ)) → ℂ)
    (qcoeff : (Fin (a.words root).length → JetLeg × Q[Γ]) → ℂ) (coeff : ℂ) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist p θ
    let proj (v : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
      fun j => ((v j).1, ((v j).2 : Q[Γ]))
    (∀ w, HasSum (fun v : {v // proj v = w} => marked v.val) (qcoeff w) ∧
      Summable (fun v : {v // proj v = w} => ‖marked v.val‖)) →
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (m : ℕ) (α : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ m α j γ, ‖phase m α j γ‖ = 1,
    let u := fun i => (bulk i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hbulk i)
    let e := fun i => finCongr (hlen i)
    let α (i : Fin (r + 1)) (j : Fin (degree i + 2)) :=
      (z ((a.words i).get ((e i).symm j))).1
    let x (i : Fin (r + 1)) (j : Fin (degree i + 2)) :=
      (z ((a.words i).get ((e i).symm j))).2
    let U (i : Fin (r + 1)) := if i = root then
        qcoeff (fun j => z ((a.words root).get j))
      else ((degree i + 2).factorial : ℂ)⁻¹ *
        finiteVolumeBBFRescaledInput Γ τ κ s (u i) (degree i) (col i) (α i) (x i)
    let V (i : Fin (r + 1)) : (Fin (a.words i).length → JetLeg) →
        (Fin (a.words i).length → ℤ × ℤ) → ℂ :=
      if hi : i = root then hi.symm ▸ (fun l y => marked (fun j => (l j, y j)))
      else fun l y => witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
        (l ∘ (e i).symm) (y ∘ (e i).symm)
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun j => z (Fin.castAdd n j))
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      let v := l.2 - m.2
      τ (infraredLabelFlavor l.1.1) v *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
    let X := {w : Fin (q + q + n) → JetLeg × (ℤ × ℤ) // ∀ j,
      ((w j).1, ((w j).2 : Q[Γ])) = z j}
    let C (w : X) := jetKernelOneStepCovariance G (fun j => w.val (Fin.castAdd n j))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let planar (w : X) := coeff * jetKernelOneStepInputProduct a V w.val *
      (contractionCovarianceProduct (C w) h.2.val * I (C w))
    let defect (w : X) := coeff * jetKernelOneStepInputProduct a V w.val *
      (contractionCovarianceProduct (C w) h.2.val * (I J - I (C w)))
    Summable (fun w => ‖planar w‖) ∧ Summable (fun w => ‖defect w‖) ∧
      coeff * ((∏ i, U i) * (contractionCovarianceProduct J h.2.val * I J)) -
        (∑' w, planar w) = ∑' w, defect w := by
  intro s τ proj hmarked χ phase hphase u e α x U V
  have hτ (w : Fin 2) (v : ℤ × ℤ) : ‖τ w v‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) v * θ v‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hV (i : Fin (r + 1)) (hi : i ≠ root) (l : Fin (a.words i).length → JetLeg)
      (y : Fin (a.words i).length → ℤ × ℤ) t :
      V i l (fun j => y j + t) = V i l y := by
    simp only [V, dite_eq_right hi]
    exact witnessLastModeLiftedVacuumRow_translate (bulk i) θ ρ s (degree i) (col i)
      (l ∘ (e i).symm) (y ∘ (e i).symm) t
  let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → ℤ × ℤ //
    (i ≠ root → y (pivot i) = 0) ∧ ∀ j, (y j : Q[Γ]) =
      (z ((a.words i).get j)).2 - if i = root then 0 else (z ((a.words i).get (pivot i))).2}
  let F (i : Fin (r + 1)) (y : Y i) := V i (fun j => (z ((a.words i).get j)).1) y.val
  have hrows (i : Fin (r + 1)) :
      Summable (fun y => ‖F i y‖) ∧ HasSum (F i) (U i) := by
    by_cases hi : i = root
    · subst i
      let w := fun j => z ((a.words root).get j)
      let E : Y root ≃ {v // proj v = w} :=
        { toFun := fun y => ⟨fun j => ((w j).1, y.val j), funext fun j =>
            Prod.ext rfl (by simpa only [ite_true, sub_zero] using y.property.2 j)⟩
          invFun := fun v => ⟨fun j => (v.val j).2, ⟨fun hf => (hf rfl).elim, fun j => by
            simpa only [ite_true, sub_zero] using congrArg Prod.snd (congrFun v.property j)⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun v => Subtype.ext (funext fun j =>
            Prod.ext (congrArg Prod.fst (congrFun v.property j)).symm rfl) }
      have hE (y : Y root) : marked (E y).val = F root y := by
        simp only [F, V, dite_true]
        rfl
      have hz := hmarked w
      refine ⟨?_, ?_⟩
      · simpa only [Function.comp_def, hE] using E.summable_iff.mpr hz.2
      · simpa only [Function.comp_def, hE, U, ite_true] using E.hasSum_iff.mpr hz.1
    · let Y₁ := {y : Fin (degree i + 2) → ℤ × ℤ //
        y (e i (pivot i)) = 0 ∧ ∀ j, (y j : Q[Γ]) = x i j - x i (e i (pivot i))}
      let E : Y i ≃ Y₁ :=
        { toFun := fun y => ⟨y.val ∘ (e i).symm, by
            refine ⟨?_, ?_⟩
            · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using y.property.1 hi
            · intro j
              simpa only [x, Function.comp_apply, Equiv.symm_apply_apply, ite_eq_right hi]
                using y.property.2 ((e i).symm j)⟩
          invFun := fun y => ⟨y.val ∘ e i, by
            refine ⟨fun _ => y.property.1, ?_⟩
            intro j
            simpa only [x, Function.comp_apply, Equiv.symm_apply_apply, ite_eq_right hi]
              using y.property.2 (e i j)⟩
          left_inv := fun y => Subtype.ext (funext fun j => by simp)
          right_inv := fun y => Subtype.ext (funext fun j => by simp) }
      obtain ⟨hab, hsum⟩ := witnessLastMode_liftedVacuumRow_hasSum_at_pivot
        (bulk i) Γ θ hθ κ ρ s hκ hρ hs (hbulk i) (degree i) (heven i hi)
        (col i) (α i) (x i) (e i (pivot i)) hphase
      exact ⟨E.symm.summable_iff.mp (show Summable (fun y : Y₁ => ‖F i (E.symm y)‖) from by
          convert hab using 2
          simp [F, V, hi, E, α, Function.comp_def]),
        E.symm.hasSum_iff.mp (show HasSum (fun y : Y₁ => F i (E.symm y)) (U i) from by
          convert hsum using 2
          · simp [F, V, hi, E, α, Function.comp_def]
          · exact ite_eq_right hi)⟩
  exact witnessEndpoint_quotientTree_sub_eq_absoluteLiftSum Γ τ hτ D k κ c₁ cΓ cGram g hm hg hcost
    a h root z pivot base hbase V hV U coeff (fun i => (hrows i).1) (fun i => (hrows i).2)

end TiltedIsing.Impl.Transfer
