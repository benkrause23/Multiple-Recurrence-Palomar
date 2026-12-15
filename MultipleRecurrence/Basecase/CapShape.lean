module

public import MultipleRecurrence.Basecase.Shape

/-! # The shape exponent `capShape`

The absolute exponent of the second alternative's shape, chosen from the proved
`second_alternative_shape`, and its nonnegativity. -/

@[expose] public section

namespace MultilinearJumps
namespace BasecaseSetup

noncomputable def capShape : ℝ := Classical.choose second_alternative_shape

theorem capShape_nonneg : 0 ≤ capShape := (Classical.choose_spec second_alternative_shape).1

end BasecaseSetup
end MultilinearJumps

end
