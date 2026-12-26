import Basis.Verwijzing

/-!
# Wro, art. 6.20: de afrekening van een exploitatieplan

Bron: BWBR0020449, toestand van 1 juli 2021, de laatste vóór de intrekking per 1 januari 2024. Art. 4.111a Invoeringswet Omgevingswet gebruikt dit
artikel nog. Bedragen in centen.
-/

namespace Wetgeving.WetRuimtelijkeOrdening

/-- Art. 6.20 lid 3: is de herberekende bijdrage "meer dan vijf procent lager" dan de betaalde, dan betaalt de gemeente het verschil terug, "voor zover
het groter is dan vijf procent". Zonder rente; afgerond naar beneden op een cent. -/
@[artikel "6.20" 3]
def art6_20_lid3_terugbetaling (betaald herberekend : Nat) : Nat :=
  if 100 * herberekend < 95 * betaald then (95 * betaald - 100 * herberekend) / 100 else 0

end Wetgeving.WetRuimtelijkeOrdening
