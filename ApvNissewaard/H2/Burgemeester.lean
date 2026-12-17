import ApvNissewaard.H2.Lokaal

namespace Apv.H2

/-- APV 2:74: op openbare plaatsen ophouden met het kennelijke handelsdoel. -/
def art2_74_verboden (openbarePlaats ophouden kennelijkDoelAfleverenAanbiedenVerwervenOfBemiddelen
    opiumwet2Of3OfGelijkend : Prop) : Prop :=
  openbarePlaats ∧ ophouden ∧ kennelijkDoelAfleverenAanbiedenVerwervenOfBemiddelen ∧
    opiumwet2Of3OfGelijkend

/-- APV 2:74a: gebruik, toediening, voorbereiding of voorhanden hebben voor gebruik. -/
def art2_74a_verboden (wegAndereOpenbarePlaatsOfPubliekGebouw gebruikOfAanverwanteHandeling
    opiumwet2Of3OfGelijkend : Prop) : Prop :=
  wegAndereOpenbarePlaatsOfPubliekGebouw ∧ gebruikOfAanverwanteHandeling ∧ opiumwet2Of3OfGelijkend

/-- APV 2:74b leden 1 en 2: deelneming aan een druggerelateerde verzameling. -/
def art2_74b_verboden (aantal : Nat) (deelnemer aangewezenOpenbarePlaats drugsverband : Prop) : Prop :=
  4 < aantal ∧ deelnemer ∧ aangewezenOpenbarePlaats ∧ drugsverband

/-- APV 2:74b lid 3: toepasselijk politiebevel moet worden opgevolgd. -/
def art2_74b_lid3_bevelplicht (aantal : Nat)
    (aanwezig aangewezenOpenbarePlaats politiebevel : Prop) : Prop :=
  4 < aantal ∧ aanwezig ∧ aangewezenOpenbarePlaats ∧ politiebevel

/-- APV 2:74c lid 1: gronden voor het eerste bevel van drie kalendermaanden. -/
def art2_74c_lid1_kanBevelen (aangewezenGebiedMetErnstigeOverlast openbarePlaats ophouden
    aannemelijkVerkoopdoel relevanteAntecedenten : Prop) : Prop :=
  aangewezenGebiedMetErnstigeOverlast ∧ openbarePlaats ∧ ophouden ∧ aannemelijkVerkoopdoel ∧
    relevanteAntecedenten

/-- APV 2:74c leden 1 en 2: duur van de eerste en de herhaalde gebiedsontzegging. -/
def art2_74c_duurToegestaan (herhaald : Bool) (maanden : Nat) : Prop :=
  if herhaald then 0 < maanden ∧ maanden ≤ 6 else maanden = 3

/-- APV 2:74c lid 2: herhaalde gedraging binnen een kalenderjaar na het eerdere bevel. -/
def art2_74c_lid2_kanBevelen (eerderBevelLid1 herhalingBinnenJaar voorwaardenLid1 : Prop) : Prop :=
  eerderBevelLid1 ∧ herhalingBinnenJaar ∧ voorwaardenLid1

/-- APV 2:74c lid 3: onmiddellijk vertrekken en gedurende de gelding wegblijven. -/
def art2_74c_lid3_nageleefd (bevel onmiddellijkVertrokken weggeblevenGedurendeGelding : Prop) : Prop :=
  bevel → onmiddellijkVertrokken ∧ weggeblevenGedurendeGelding

/-- De limitatieve lijst van voorschriften in APV 2:75. -/
inductive Art2_75_Voorschrift where
  | art2_1_lid1 | art2_10_lid1 | art2_11 | art2_16 | art2_23_lid1 | art2_47_lid1
  | art2_48_lid1 | art2_49_lid1 | art2_49_lid2 | art2_50 | art2_73_lid1 | art2_73_lid2
  | art5_34_lid1

/-- APV 2:75: groepsgewijze niet-naleving en voorwaarden van art. 154a Gemeentewet. -/
def art2_75_kanOphouden (groepsgewijsNietNageleefd : Art2_75_Voorschrift → Prop)
    (voorwaarden154a aangewezenGroepEnPlaats tijdelijk : Prop) : Prop :=
  (∃ v, groepsgewijsNietNageleefd v) ∧ voorwaarden154a ∧ aangewezenGroepEnPlaats ∧ tijdelijk

/-- APV 2:76: bevoegdheid tot aanwijzing van een veiligheidsrisicogebied. -/
def art2_76_kanAanwijzen (voorwaarden151b ordeverstoringDoorWapens ernstigeVreesDaarvoor : Prop) : Prop :=
  voorwaarden151b ∧ (ordeverstoringDoorWapens ∨ ernstigeVreesDaarvoor)

/-- APV 2:77: tijdelijk cameratoezicht op openbare en andere voor ieder toegankelijke plaatsen. -/
def art2_77_kanPlaatsen (voorwaarden151c toezicht bepaaldeDuur openbarePlaats
    andereVoorIederToegankelijkePlaats : Prop) : Prop :=
  voorwaarden151c ∧ toezicht ∧ bepaaldeDuur ∧ (openbarePlaats ∨ andereVoorIederToegankelijkePlaats)

/-- APV 2:78 leden 1–3: maximumduur in minuten en voorwaarden voor herhaling. -/
def art2_78_kanBevelen (relevantBelang strafbaarFeitOfOrdeverstoring openbaarGebiedInGemeente : Prop)
    (herhaald : Bool) (minuten : Nat) (eerderBevelLid1 binnenZesMaandenNaBevelLid1Of2 : Prop) : Prop :=
  relevantBelang ∧ strafbaarFeitOfOrdeverstoring ∧ openbaarGebiedInGemeente ∧
    (if herhaald then eerderBevelLid1 ∧ binnenZesMaandenNaBevelLid1Of2 ∧ minuten ≤ 6 * 7 * 1440
      else minuten ≤ 72 * 60)

/-- APV 2:78 lid 4: het bevel moet worden beperkt als persoonlijke omstandigheden dat vereisen. -/
def art2_78_lid4_nageleefd (beperkingNoodzakelijk bevelBeperkt : Prop) : Prop :=
  beperkingNoodzakelijk → bevelBeperkt

/-- APV 2:78 lid 5: tijdelijke ontheffing op aanvraag. -/
def art2_78_lid5_kanOntheffen (aanvraag betrekkingOpBevel tijdelijk : Prop) : Prop :=
  aanvraag ∧ betrekkingOpBevel ∧ tijdelijk

/-- APV 2:78 lid 6: geen positieve fictieve beschikking. -/
def art2_78_lid6_lexSilentioPositivo : Bool := false

/-- APV 2:79 lid 1: zorgplicht bij ernstige en herhaaldelijke hinder voor omwonenden. -/
def art2_79_lid1_overtreding (gebruikerOfVerhuurderInZinVan151d gedragingInVanuitOfNabijWoningOfErf
    ernstigeHinder herhaaldeHinder voorOmwonenden : Prop) : Prop :=
  gebruikerOfVerhuurderInZinVan151d ∧ gedragingInVanuitOfNabijWoningOfErf ∧
    ernstigeHinder ∧ herhaaldeHinder ∧ voorOmwonenden

/-- De limitatieve hinderbronnen in APV 2:79 lid 4. -/
inductive Art2_79_Hinderbron where
  | dieren | geluid | geur | intimidatie | vervuiling | verwaarlozing

/-- APV 2:79 leden 2–4: bevoegdheid tot last, die een aanwezigheidsverbod kan omvatten.
De externe voorwaarden voor beide typen last komen uit de Gemeentewet en Awb. -/
def art2_79_kanLastOpleggen (zorgplichtGeschonden andereInstrumentenZonderResultaat
    voorwaardenLast : Prop) (bronnenVanErnstigeHerhaaldeHinder : List Art2_79_Hinderbron) : Prop :=
  zorgplichtGeschonden ∧ andereInstrumentenZonderResultaat ∧ voorwaardenLast ∧
    bronnenVanErnstigeHerhaaldeHinder ≠ []

/-- APV 2:79 lid 3: toegestane inhoud van de last. -/
def art2_79_lid3_kanAanwezigheidVerbieden (lastToegestaan inOfBijWoningOfErf : Prop) : Prop :=
  lastToegestaan ∧ inOfBijWoningOfErf

/-- APV 2:79 lid 5: de burgemeester stelt beleid over de uitoefening van de bevoegdheid vast. -/
def art2_79_lid5_nageleefd (beleidGedragsaanwijzingVastgesteld : Prop) : Prop :=
  beleidGedragsaanwijzingVastgesteld

end Apv.H2
