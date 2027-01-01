import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H01.Begrippen
import Wetgeving.Rijk.Grondwet.H01.Persoon
import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten
import Wetgeving.Rijk.Grondwet.H02.KoninklijkGezag
import Wetgeving.Rijk.Grondwet.H05.Bestuur
import Wetgeving.Rijk.Grondwet.H05.Buitenland
import Wetgeving.Rijk.Grondwet.H07.Decentraal

/-!
# Grondwet: waar de wetgever niet mag delegeren

De Grondwet geeft de wetgever tientallen opdrachten. Of hij de uitvoering aan een ander mag overlaten, hangt af van de formule
(`Wetsterm`): "bij de wet" en "de wet bepaalt" niet, "de wet regelt" en "bij of krachtens de wet" wel. Dit overzicht zet een aantal
opdrachten naast elkaar en rekent na bij welke een lagere regeling volstaat.
-/

namespace Wetgeving.Grondwet

/-- Opdrachten uit verschillende hoofdstukken, met hun vindplaats. -/
def opdrachten : List (String × Opdracht) :=
  [("2 lid 1", art2_lid1_nederlanderschap), ("2 lid 2", art2_lid2_vreemdelingen), ("2 lid 3", art2_lid3_voorschriften),
   ("10 lid 2", art10_lid2_persoonsgegevens), ("15 lid 2", art15_lid2_termijn), ("19 lid 2", art19_lid2_arbeid),
   ("20 lid 2", art20_lid2_socialeZekerheid), ("20 lid 3", art20_lid3_regeling), ("37 lid 2", art37_lid2_benoeming),
   ("39", art39_lidmaatschap), ("53 lid 1", art53_lid1_grenzen), ("59", art59_kiesrecht), ("98 lid 2", art98_lid2_dienstplicht),
   ("99a", art99a_civieleVerdediging), ("105 lid 1", art105_lid1_begroting),
   ("105 lid 3", art105_lid3_verantwoording), ("105 lid 4", art105_lid4_beheer), ("106", art106_geldstelsel),
   ("109", art109_ambtenaren), ("111", art111_ridderorden), ("123 lid 2", art123_lid2_grenzen),
   ("126", art126_ambtsinstructie), ("129 lid 5", art129_lid5_onverenigbaar), ("131", art131_wijze),
   ("132 lid 1", art132_lid1_inrichting), ("132 lid 6, belastingen", art132_lid6_belastingen),
   ("132 lid 6, verhouding tot het Rijk", art132_lid6_financieleVerhouding), ("135", art135_samenwerking)]

/-- Bij deze opdrachten moet de formele wetgever zelf beslissen. -/
theorem delegatieUitgesloten :
    (opdrachten.filter fun o => !o.2.term.delegatie).map (·.1) =
      ["2 lid 3", "15 lid 2", "37 lid 2", "53 lid 1", "105 lid 1", "111", "126", "129 lid 5", "131", "132 lid 6, belastingen"] := by
  decide

/-- Hier mag de wetgever ook niets doen ("kan"); in de andere gevallen is stilzitten in strijd met de Grondwet. -/
theorem vrijeBevoegdheden :
    (opdrachten.filter fun o => o.2.nageleefd none).map (·.1) = ["53 lid 1", "99a", "111", "126"] := by decide

/-- In de letterlijke lezing, waarin alleen "krachtens" delegatie opent, zou geen van deze opdrachten bij amvb mogen worden
uitgevoerd. De lezing maakt dus voor achttien van de achtentwintig opdrachten verschil. -/
theorem letterlijkeLezing :
    (opdrachten.filter fun o => o.2.term.toegestaanLetterlijk .krachtensWet).length = 0 ∧
      (opdrachten.filter fun o => o.2.term.toegestaan .krachtensWet).length = 18 ∧ opdrachten.length = 28 := by decide

/-- Een belasting van het Rijk wordt geheven "uit kracht van een wet" (art. 104), wat delegatie van onderdelen toelaat. Welke
belastingen een gemeente of provincie mag heffen, moet de formele wet zelf bepalen (art. 132 lid 6). -/
theorem belastingen : (art104_grondslag .belasting).toegestaan .krachtensWet = true ∧
    art132_lid6_belastingen.nageleefd (some .krachtensWet) = false := by decide

/-- Een heffing die onder art. 1 lid 2 AWR als rijksbelasting geldt, valt onder de grondslag
'uit kracht van een wet' van de eerste volzin van art. 104. -/
theorem art104_rijksbelastingen (soort : Rijksheffing) (vanRijkswege doorRijksbelastingdienst : Bool)
    (h : AlgemeneWetInzakeRijksbelastingen.art1_lid2_rijksbelasting
      (soort == .belasting) vanRijkswege doorRijksbelastingdienst = true) :
    art104_grondslag soort = .bijOfKrachtens := by
  cases soort <;> simp_all [AlgemeneWetInzakeRijksbelastingen.art1_lid2_rijksbelasting, art104_grondslag]

end Wetgeving.Grondwet
