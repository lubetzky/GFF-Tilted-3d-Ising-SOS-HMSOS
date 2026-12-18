-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedOutput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFColorChart

/-! # Signed transport from complete-word fibers to selected rows -/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the signed difference over the contracted quotient tuples and
write the bulk term as the image sum of the actual bulk contraction. -/
theorem finiteVolumeBBF_normalizedContraction_sub_periodized_of_wordDefect
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) (pin : Fin n)
    (W : {v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (q + q) pin)).2 = 0} → ℂ)
    (hbulk : ∀ z, Summable (fun v : FiniteVolumeBBFWordFiber Γ z α x pin =>
      ‖finiteVolumeBBFLiftedWordBulk a K G v.val.val‖))
    (hword : ∀ z,
      finiteVolumeBBFLiftedWordBulk a Kq J (jetKernelOneStepOccurrences z α x) -
        (∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, finiteVolumeBBFLiftedWordBulk a K G v.val.val) =
      ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, W v.val) :
    jetKernelOneStepNormalizedContraction a J Kq α x -
      (∑' y : {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val) =
      jetKernelOneStepDatumNormalization a *
        (∑ z, ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, W v.val) := by
  let bulk (z : Fin (q + q) → JetLeg × Q[Γ]) :=
    ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, finiteVolumeBBFLiftedWordBulk a K G v.val.val
  let wind (z : Fin (q + q) → JetLeg × Q[Γ]) :=
    ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, W v.val
  have hbulkSum : jetKernelOneStepDatumNormalization a * (∑ z, bulk z) =
      ∑' y : {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val :=
    finiteVolumeBBF_liftedWordBulk_sum_eq_periodizedContraction Γ a K G α x pin hbulk
  rw [← hbulkSum]
  have h (z : Fin (q + q) → JetLeg × Q[Γ]) :
      jetKernelOneStepInputProduct a Kq (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance J z) - bulk z = wind z := by
    simpa only [bulk, wind, finiteVolumeBBFLiftedWordBulk,
      jetKernelOneStepOccurrences, Fin.append_left] using hword z
  exact jetKernelOneStepNormalizedContraction_sub_sum_of_wordDefect a J Kq α x bulk wind h

/-- The bulk unit pairing in the same gauge as the periodized endpoint
and shifted-grid unit pairing. -/
@[expose] noncomputable def finiteVolumeBBFLiftedUnitPairing
    (D : AdaptedInfraredCutoffData) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (s cGram : ℝ)
    (l m : JetLeg × (ℤ × ℤ)) : ℂ :=
  let Δ := l.2 - m.2
  τ (infraredLabelFlavor l.1.1) Δ *
    jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, Δ) (m.1, 0)

set_option backward.isDefEq.respectTransparency false in
/-- Periodization of an actual selected unit contraction. The retained
pin lies in one original endpoint, and the residual Gram difference
is taken on that same pinned lift. -/
theorem JetKernelOneStepColorDatum.quotientContraction_sub_periodized_eq_liftSum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < infraredScale D.shell k)
    (hV : ∀ i, (V i).FiniteAt κ ρ (infraredScale D.shell k))
    (α : Fin d.external → JetLeg) (x : Fin d.external → Q[Γ])
    (pin : Fin d.external) (hx : x pin = 0) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (n : ℕ) (β : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
      (χ (β j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ n β j γ, ‖phase n β j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let Kq := d.quotientInput Γ τ κ s u
    let K := d.liftedInput V τ ρ s
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let W := finiteVolumeBBFLiftedWordDefect (q := d.pairs) (n := d.external) a K G J
      (fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ])))
    jetKernelOneStepNormalizedContraction a J Kq α x -
      (∑' y : {y : Fin d.external → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val) =
      jetKernelOneStepDatumNormalization a *
        (∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
          ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, W v.val.val) := by
  intro s τ χ phase hphase u Kq K G J a W
  obtain ⟨root, pivot, hp⟩ := d.retained_pivot_exists pin
  let Z := Fin (d.pairs + d.pairs) → JetLeg × Q[Γ]
  let word (z : Z) := jetKernelOneStepOccurrences z α x
  let pinWord (z : Z) :
      {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Q[Γ] //
        (v ((a.words root).get (pivot root))).2 = 0} := ⟨word z, by
          rw [hp]
          simpa only [word, jetKernelOneStepOccurrences, Fin.append_right] using hx⟩
  let pos (z : Z) (i : Fin (r + 1)) := (word z ((a.words i).get (pivot i))).2
  let base (z : Z) : {b : Fin (r + 1) → ℤ × ℤ // b root = 0} :=
    ⟨fun i => if i = root then 0 else (pos z i).out, ite_eq_left rfl⟩
  have hb (z : Z) (i : Fin (r + 1)) : ((base z).val i : Q[Γ]) = pos z i := by
    classical
    dsimp only [base]
    split_ifs with hi
    · subst i
      exact (pinWord z).property.symm
    · exact Quotient.out_eq _
  let X (z : Z) := FiniteVolumeBBFWordFiber Γ z α x pin
  let W' (v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0}) := W v.val
  have h (z : Z) :
      Summable (fun v : X z => ‖finiteVolumeBBFLiftedWordBulk a K G v.val.val‖) ∧
      finiteVolumeBBFLiftedWordBulk a Kq J (word z) -
        (∑' v : X z, finiteVolumeBBFLiftedWordBulk a K G v.val.val) =
      ∑' v : X z, W' v.val := by
    -- The pin index is the only dependency of the word fibers on the pivots.
    have hh := d.quotientWord_sub_eq_liftSum V Γ θ hθ D k κ ρ c₁ cΓ cGram g hm hg
      hcost hκ hρ hs hV root pivot (pinWord z) (base z) (hb z) hphase
    -- Reindex the root pin and identify the two quotient covariance matrices.
    dsimp only [pinWord] at hh
    rw [hp] at hh
    let π := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
    have hJ (v : X z) :
        jetKernelOneStepCovariance J
          (fun i => π (v.val.val (Fin.castAdd d.external i))) =
        jetKernelOneStepCovariance J (fun i => word z (Fin.castAdd d.external i)) :=
      congrArg (jetKernelOneStepCovariance J) (funext fun i =>
        congrFun v.property (Fin.castAdd d.external i))
    refine ⟨hh.1, ?_⟩
    refine hh.2.2.trans ?_
    apply tsum_congr
    intro v
    let C : Matrix (Fin d.pairs) (Fin d.pairs) ℂ := jetKernelOneStepCovariance G (fun i => v.val.val (Fin.castAdd d.external i))
    change finiteVolumeBBFWordDefectOfMatrices (q := d.pairs) (n := d.external) a K v.val.val
        (jetKernelOneStepCovariance J (fun i => word z (Fin.castAdd d.external i))) C =
      finiteVolumeBBFWordDefectOfMatrices (q := d.pairs) (n := d.external) a K v.val.val
        (jetKernelOneStepCovariance J (fun i => π (v.val.val (Fin.castAdd d.external i)))) C
    exact congrArg (fun M => finiteVolumeBBFWordDefectOfMatrices (q := d.pairs) (n := d.external) a K v.val.val M C)
      (hJ (show X z from v)).symm
  exact finiteVolumeBBF_normalizedContraction_sub_periodized_of_wordDefect Γ a K G Kq J
    α x pin W' (fun z => (h z).1) (fun z => (h z).2)

end TiltedIsing.Impl.RG
