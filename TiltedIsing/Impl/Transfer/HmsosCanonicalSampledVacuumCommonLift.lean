-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedChannelSplit
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedUnitChannels

/-! # The signed common-lift difference in vacuum engineering units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- A unit-normalized measured vacuum channel differs from its native
planar channel by the signed principal cofactor and the nonprincipal
image sums. This is on the complete fast word, before any cancellation
between Wick histories or any arity sum. The same normalization
multiplies all three signed sums (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumUnitChannel_split_principal_and_long
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hc : 0 < cGram)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + 0) → JetLeg) (x : Fin (q + q + 0) → Q[Γ])
    (hblack : ∀ i : Fin q, (α (Fin.castAdd 0 (Fin.castAdd q i))).1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (α (Fin.castAdd 0 (Fin.natAdd q i))).1.val % 2 = 1)
    (b : Fin (r + 1) → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((a.words i).get (pivot i)))
    (U S : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hU : ∀ i y t, U i (fun j => y j + t) = U i y)
    (factor : ℂ) (value : Fin (r + 1) → ℂ) :
    let W := {z : Fin (q + q + 0) → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      ∀ i ∉ pins, z ((a.words i).get (pivot i)) = b i}
    let baseline (z : W) := ∏ i, (if i ∈ pins then S i else U i) (fun j => z.val ((a.words i).get j))
    Summable (fun z => ‖baseline z‖) → HasSum baseline (∏ i, value i) →
    let s := infraredScale D.shell k
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun j => (α (Fin.castAdd 0 j), x (Fin.castAdd 0 j)))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let C (z : Fin (q + q + 0) → ℤ × ℤ) :=
      jetKernelOneStepCovariance G (fun j => (α (Fin.castAdd 0 j), z (Fin.castAdd 0 j)))
    let X := {z : Fin (q + q + 0) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}
    let Y := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let zeroImage : Y := ⟨0, rfl, fun _ _ => rfl⟩
    let ends (v : X × Y) := ∏ i, if i ∈ pins then
        S i (fun j => v.1.val ((a.words i).get j) - (v.2.val i).val)
      else U i (fun j => v.1.val ((a.words i).get j))
    let lines (z : X) := contractionCovarianceProduct (C z.val) h.2.val
    let planar (z : X) := (factor * sourceRGWickHistorySign a h * ends (z, zeroImage)) *
      (lines z * I (C z.val))
    let principal (z : X) := (factor * sourceRGWickHistorySign a h * ends (z, zeroImage)) *
      (lines z * (I J - I (C z.val)))
    let long (v : X × {y : Y // y ≠ zeroImage}) :=
      (factor * sourceRGWickHistorySign a h * ends (v.1, v.2.val)) * (lines v.1 * I J)
    Summable (fun z => ‖planar z‖) ∧ Summable (fun z => ‖principal z‖) ∧
    Summable (fun v => ‖long v‖) ∧
      (factor * ∏ i, value i) * renormalizedVertexBBFChannel a J h.1.val h.2.val - (∑' z, planar z) =
        (∑' z, principal z) + ∑' v, long v := by
  intro W baseline hBase hBaseSum s G J I C X Y zeroImage ends lines planar principal long
  let L (i : Fin q) := (α (Fin.castAdd 0 (Fin.castAdd q i)), x (Fin.castAdd 0 (Fin.castAdd q i)))
  let R (j : Fin q) := (α (Fin.castAdd 0 (Fin.natAdd q j)), x (Fin.castAdd 0 (Fin.natAdd q j)))
  let degree := (∑ i, (L i).1.2.order) + ∑ j, (R j).1.2.order
  let normFactor : ℂ := ((cGram * s : ℝ) : ℂ) ^ q * (s : ℂ) ^ degree
  let Cgrid : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (L i)) (finiteVolumeBBFSiteLeg Γ (R j))
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two k)
  have hn : normFactor ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_pos hc hs).ne'))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  have hfactor :
      (factor / normFactor * ((cGram * s : ℝ) : ℂ) ^ q) * (s : ℂ) ^ degree = factor := by
    rw [mul_assoc, show ((cGram * s : ℝ) : ℂ) ^ q * (s : ℂ) ^ degree = normFactor from rfl]
    exact div_mul_cancel₀ factor hn
  have hScale : renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val =
      normFactor * renormalizedVertexBBFChannel a J h.1.val h.2.val :=
    hmsosSampledShell_gridChannel_eq_scaledUnit Γ τ g hs (mul_pos hc hs) a h L R hblack hwhite
  have hMeasured :
      (factor / normFactor * ∏ i, value i) * renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val =
        (factor * ∏ i, value i) * renormalizedVertexBBFChannel a J h.1.val h.2.val := by
    rw [hScale]
    calc
      _ = ((factor / normFactor) * normFactor) *
          (∏ i, value i) * renormalizedVertexBBFChannel a J h.1.val h.2.val := by ac_rfl
      _ = _ := by rw [div_mul_cancel₀ factor hn]
  have hLift := hmsosSampledShell_gridChannel_split_principal_and_long Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg hcost hc a h pins root hroot pivot α x hblack hwhite b hb U S hU (factor / normFactor) value
    hBase hBaseSum
  dsimp only [s, L, R, degree, Cgrid] at hfactor hMeasured
  simp only [hfactor, hMeasured] at hLift
  exact hLift

end TiltedIsing.Impl.Transfer

end
