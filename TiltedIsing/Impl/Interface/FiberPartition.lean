-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ImageLaw
public import TiltedIsing.Impl.Models.Basic
public import TiltedIsing.Frozen.Defs.IsBubbleFree

/-!
# Third-stage interface-to-SOS fiber

The fiber partition function at §3.3 [`sec:interface`], sums the one-step excess
over admissible bubble-free interfaces mapping to a fixed SOS surface. Here an interface is a
configuration in the finite tilted cylinder satisfying the frozen no-bubble condition, and its
third Tetris image is the SOS surface. The finite-cylinder carrier is finite by the configuration finiteness theorem.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris

/-- A finite-cylinder Ising interface configuration before imposing the no-bubble condition. -/
abbrev InterfaceCylinderConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {σ : Cube → Bool // σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}

/-- Admissible bubble-free interfaces in the finite tilted cylinder
(§3.3 [`sec:interface`]). -/
abbrev BubbleFreeInterfaceConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {I : InterfaceCylinderConfig n Θ₁ Θ₂ M // TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M I.1}

/-- SOS reference heights in the finite tilted cylinder, represented by their graph spins. -/
abbrev SosCylinderHeight (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {h : Square → ℤ // sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
    IsGraphConfiguration (sosSpin h)}

/-- The truncated third-stage fiber above a fixed SOS surface. The final conjunct is the source's
finite-distance column cutoff (§3.3 [`sec:interface`]; §2.2 [`sec:enumeration`]). -/
abbrev InterfaceToSosFiber (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :=
  {I : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M //
    tetris 2 I.1.1 = sosSpin S.1 ∧ FiberTruncation S.1 J (column I.1.1)}

/-- The source one-step excess `E₃(I;S)=A(I)-A(S)`, represented by the difference of the
per-period plaquette areas (§3.3 [`sec:interface`]). -/
noncomputable def interfaceToSosExcess (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M) (S : SosCylinderHeight n Θ₁ Θ₂ M) : ℝ :=
  (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
    (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ)

/-- The third-stage fiber partition function over an SOS surface (§3.3 [`sec:interface`]). Its sum is finite because the physical finite-cylinder configuration space is
finite; it retains the bubble-free restriction in the fiber. -/
noncomputable def interfaceToSosFiberPartitionFunction (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M) : ℝ := by
  classical
  letI : Fintype (InterfaceCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  letI : Fintype (BubbleFreeInterfaceConfig n Θ₁ Θ₂ M) := Fintype.ofFinite _
  letI : Fintype (InterfaceToSosFiber n Θ₁ Θ₂ M J S) := Fintype.ofFinite _
  exact ∑ I : InterfaceToSosFiber n Θ₁ Θ₂ M J S,
    Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)

end TiltedIsing.Impl.Interface

end
