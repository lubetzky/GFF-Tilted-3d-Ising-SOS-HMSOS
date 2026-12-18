-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalCutoff
public import TiltedIsing.Impl.Erasure.Proposition
import TiltedIsing.Impl.Transfer.PhysicalInterfaceVolumeTranslation

/-! # The rooted-interface clause of the Ising joint cutoff -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

/-- The discrete carrier of the rooted interfaces in Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
def IsingCutoffRoot (n Θ₁ Θ₂ : ℕ+) := PhysicalInterfaceRoot n Θ₁ Θ₂

instance {n Θ₁ Θ₂ : ℕ+} : MeasurableSpace (IsingCutoffRoot n Θ₁ Θ₂) := ⊤

/-- Erase the full cylinder and apply the column-magnetization root. -/
def isingCutoffRootOf {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (σ : tiltedConfigs n Θ₁ Θ₂ M) : IsingCutoffRoot n Θ₁ Θ₂ :=
  let h := TiltedIsing.Impl.Erasure.ising_erasure_proposition 0 n Θ₁ Θ₂ M
  physicalInterfaceRootOf (physicalInterfaceBandInclusion
    ⟨⟨isingErasure n Θ₁ Θ₂ M σ, h.1 σ⟩, h.2.1 σ⟩)

/-- The frozen height observed on a rooted interface. -/
def isingCutoffRootHeight {n Θ₁ Θ₂ : ℕ+} (I : IsingCutoffRoot n Θ₁ Θ₂) (x : ℤ × ℤ) : ℤ :=
  columnHeight I.1.1 x - columnHeight I.1.1 0

/-- The full-cylinder law after erasure and rooting, at the source cutoff. -/
def isingFullCylinderRootLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure (IsingCutoffRoot n Θ₁ Θ₂) :=
  gibbsLaw (Set.univ : Set (tiltedConfigs n Θ₁ Θ₂ ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊))
    (fun σ => (isingEnergy n σ.1 : ℝ)) isingCutoffRootOf β

/-- The infinite-height one-sheet law on the same rooted interface carrier. -/
def isingSingleSurfaceRootLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure (IsingCutoffRoot n Θ₁ Θ₂) :=
  gibbsLaw (Set.univ : Set (IsingCutoffRoot n Θ₁ Θ₂))
    (fun I => ((isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) -
      physicalRootClusterPotential β I / β) id β

/-- Rooted-interface total variation in Proposition 6.26 [`prop:ising-joint-cutoff`]. The probability normalization and comparison are on
the entire discrete space of rooted erased interfaces. -/
def IsingJointCutoffRootedInterfaceStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
          ∃ ε : ℕ+ → ℝ, Tendsto ε atTop (𝓝 0) ∧
            ∀ᶠ n in atTop,
              IsProbabilityMeasure (isingSingleSurfaceRootLaw β n (Θ n).1 (Θ n).2) ∧
              InterfaceEventTotalVariationBound
                (isingFullCylinderRootLaw β n (Θ n).1 (Θ n).2)
                (isingSingleSurfaceRootLaw β n (Θ n).1 (Θ n).2) (ε n)

private theorem isingCutoffRootOf_height {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (σ : tiltedConfigs n Θ₁ Θ₂ M) :
    isingCutoffRootHeight (isingCutoffRootOf σ) =
      fun x => columnHeight (isingErasure n Θ₁ Θ₂ M σ) x -
        columnHeight (isingErasure n Θ₁ Θ₂ M σ) 0 := by
  let I := physicalInterfaceBandInclusion
    ⟨⟨isingErasure n Θ₁ Θ₂ M σ,
      (TiltedIsing.Impl.Erasure.ising_erasure_proposition 0 n Θ₁ Θ₂ M).1 σ⟩,
      (TiltedIsing.Impl.Erasure.ising_erasure_proposition 0 n Θ₁ Θ₂ M).2.1 σ⟩
  let k := -physicalInterfaceRootHeight I
  have he := physicalInterface_columnHeight_cubeTranslate I.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M I.1
      ((TiltedIsing.Impl.Erasure.ising_erasure_proposition 0 n Θ₁ Θ₂ M).1 σ) 2) (0, 0, k)
  funext x
  change columnHeight (interfaceVerticalTranslate I.1 k) x -
    columnHeight (interfaceVerticalTranslate I.1 k) 0 = columnHeight I.1 x - columnHeight I.1 0
  have ht : interfaceVerticalTranslate I.1 k = fun c : Cube => I.1 (c - (0, 0, k)) := by
    funext c
    simp [interfaceVerticalTranslate, Prod.add_def, sub_eq_add_neg]
  rw [ht, he]
  simp [physicalHmsosTranslate] <;> rfl

private theorem map_gibbsLaw {α γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (S : Set α) (E : α → ℝ) (f : α → γ) (g : γ → δ) (β : ℝ)
    (hg : Measurable g) :
    (gibbsLaw S E f β).map g = gibbsLaw S E (g ∘ f) β := by
  ext A hA
  rw [Measure.map_apply hg hA]
  simp only [gibbsLaw, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ (hg hA),
    Measure.sum_apply _ hA, Measure.dirac_apply' _ (hg hA), Measure.dirac_apply' _ hA]
  rfl

/-- Push the comparison through the same height observation on both
rooted interfaces. The proof of Theorem 6.4 [`thm:ising-gff-complete`] uses it only for local convergence. -/
theorem isingJointCutoffHeight_of_rootedInterface
    (hCutoff : IsingJointCutoffRootedInterfaceStatement) :
    IsingJointCutoffHeightStatement := by
  intro K hK
  obtain ⟨β₀, hβ₀, hKβ⟩ := hCutoff K hK
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ
  obtain ⟨ε, hε, hn⟩ := hKβ β hβ θ₁ θ₂ hθ Θ hΘ
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hn] with n hn
  let g := @isingCutoffRootHeight n (Θ n).1 (Θ n).2
  have hg : Measurable g := fun _ _ => trivial
  have hfull : (isingFullCylinderRootLaw β n (Θ n).1 (Θ n).2).map g =
      isingLaw β n (Θ n).1 (Θ n).2 := by
    unfold isingFullCylinderRootLaw isingLaw
    rw [map_gibbsLaw _ _ _ _ _ hg]
    congr 1
    funext σ
    exact isingCutoffRootOf_height σ
  have hsingle : (isingSingleSurfaceRootLaw β n (Θ n).1 (Θ n).2).map g =
      isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2 := by
    unfold isingSingleSurfaceRootLaw isingSingleSurfaceHeightLaw
    rw [map_gibbsLaw _ _ _ _ _ hg]
    rfl
  rw [← hfull, ← hsingle]
  haveI := hn.1
  refine ⟨⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_⟩
  intro A hA
  rw [Measure.map_apply hg hA, Measure.map_apply hg hA]
  exact hn.2 _ (hg hA)

end TiltedIsing.Impl.Transfer
end
