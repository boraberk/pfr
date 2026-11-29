module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

public section

open Set

namespace MeasureTheory
variable {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}

attribute [simp] Measurable.aemeasurable


end MeasureTheory
