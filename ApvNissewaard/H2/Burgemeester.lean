import ApvNissewaard.H2.Lokaal
import wetgeving.Gemeentewet.H09.Raad
import wetgeving.VeiligheidsrisicogebiedenNissewaard.H01.Aanwijzing

namespace Apv.H2

open Wetgeving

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

/-- APV 2:75 met een concrete ophouding in de zin van art. 154a Gemeentewet. "Tijdelijk" is
de grens van art. 154a lid 7: ten hoogste twaalf uren. -/
def art2_75_kanOphoudenGw (groepsgewijsNietNageleefd : Art2_75_Voorschrift → Prop)
    (o : Wetgeving.Gemeentewet.Art154a_Ophouding) (aangewezenGroepEnPlaats : Prop) : Prop :=
  art2_75_kanOphouden groepsgewijsNietNageleefd (o.rechtmatig = true) aangewezenGroepEnPlaats
    (o.duurMinuten ≤ Wetgeving.Gemeentewet.art154a_lid7_maximumMinuten)

/-- Een ophouding onder APV 2:75 duurt ten hoogste twaalf uur. -/
theorem art2_75_hoogstensTwaalfUur (n : Art2_75_Voorschrift → Prop)
    (o : Wetgeving.Gemeentewet.Art154a_Ophouding) (g : Prop) (h : art2_75_kanOphoudenGw n o g) :
    o.duurMinuten ≤ 12 * 60 :=
  Wetgeving.Gemeentewet.art154a_lid7_hoogstensTwaalfUur o h.2.1

/-! ## 2:76 Veiligheidsrisicogebieden -/

/-- APV 2:76: de burgemeester mag het gebied aanwijzen "overeenkomstig artikel 151b van de Gemeentewet",
bij verstoring van de openbare orde door wapens of ernstige vrees daarvoor. De verordening die art. 151b
lid 1 eist, is 2:76 zelf. -/
def art2_76_kanAanwijzen (a : Gemeentewet.Art151b_Aanwijzing) : Bool :=
  { a with verleendBijVerordening := true }.rechtmatig && (a.verstoringDoorWapens || a.ernstigeVrees)

/-- **Bevinding.** 2:76 voegt aan art. 151b alleen de vereiste verordening toe: de grond die het artikel
herhaalt, staat al in lid 1 van de wet. -/
theorem art2_76_volgt_151b (a : Gemeentewet.Art151b_Aanwijzing) (h : a.verleendBijVerordening = true) :
    art2_76_kanAanwijzen a = a.rechtmatig := by
  have e : { a with verleendBijVerordening := true } = a := by cases a; cases h; rfl
  rw [art2_76_kanAanwijzen, e]
  cases hv : a.verstoringDoorWapens <;> cases he : a.ernstigeVrees <;>
    simp [Gemeentewet.Art151b_Aanwijzing.rechtmatig, Gemeentewet.Art151b_Aanwijzing.grond, hv, he]

/-- APV 2:76: de plek ligt op dag `d` in een aangewezen veiligheidsrisicogebied. Ook de voor het publiek
openstaande gebouwen in het gebied met hun erven tellen mee. -/
def art2_76_veiligheidsrisicogebied (g : Option VeiligheidsrisicogebiedenNissewaard.Gebied) (d : Dag) :
    Bool :=
  VeiligheidsrisicogebiedenNissewaard.art1_aangewezen g (Kalender.datumVan d)

/-- De officier van justitie mag er de bevoegdheden van art. 50–52 van de Wet wapens en munitie toepassen
(art. 151b lid 1 Gemeentewet), als duur en gebied niet ruimer zijn dan strikt noodzakelijk. -/
def art2_76_officierBevoegd (g : Option VeiligheidsrisicogebiedenNissewaard.Gebied) (d : Dag)
    (striktNoodzakelijk : Bool) : Bool :=
  let b := VeiligheidsrisicogebiedenNissewaard.besluit151b striktNoodzakelijk
  g.isSome && art2_76_kanAanwijzen b && b.officierBevoegdOp d

/-- Op de peildatum mag er in de vier gebieden preventief worden gefouilleerd, daarbuiten niet. Na 15 maart
2024 geldt dit besluit niet meer. -/
example :
    art2_76_veiligheidsrisicogebied (some .a) peildatum.nr = true ∧
    art2_76_veiligheidsrisicogebied none peildatum.nr = false ∧
    art2_76_officierBevoegd (some .a) peildatum.nr true = true ∧
    art2_76_officierBevoegd (some .a) peildatum.nr false = false ∧
    art2_76_officierBevoegd (some .a) (⟨2024, 3, 16⟩ : Datum).nr true = false := by
  decide +kernel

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

/-- APV 2:79 lid 1 is de zorgplicht van art. 151d lid 1 Gemeentewet. -/
theorem art2_79_lid1_is_151d (a b c d e : Bool) :
    art2_79_lid1_overtreding (a = true) (b = true) (c = true) (d = true) (e = true) ↔
      Wetgeving.Gemeentewet.art151d_lid1_overtreding a b c d e = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp [art2_79_lid1_overtreding, Wetgeving.Gemeentewet.art151d_lid1_overtreding]

/-- APV 2:79 lid 2 legt de last bij de burgemeester, zoals art. 151d lid 2 Gemeentewet. -/
theorem art2_79_lid2_burgemeester :
    Bestuursorgaan.vanGemeentewet Wetgeving.Gemeentewet.art151d_lid2_orgaan = .burgemeester := rfl

/-- APV 2:79 lid 3 noemt geen looptijd van het aanwezigheidsverbod; die volgt uit art. 151d
lid 3 Gemeentewet: tien dagen, bij ernstige vrees verlengbaar tot ten hoogste vier weken. -/
def art2_79_lid3_looptijdToegestaan (dagen : Nat) (verlengd : Bool) : Bool :=
  Wetgeving.Gemeentewet.art151d_lid3_looptijdToegestaan dagen verlengd

theorem art2_79_lid3_hoogstens28 (n : Nat) (v : Bool)
    (h : art2_79_lid3_looptijdToegestaan n v = true) : n ≤ 28 :=
  Wetgeving.Gemeentewet.art151d_lid3_hoogstens28 n v h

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
