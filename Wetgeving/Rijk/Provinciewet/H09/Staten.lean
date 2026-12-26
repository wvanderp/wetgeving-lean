import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Gemeentewet.H09.Voorstel
import Wetgeving.Rijk.Provinciewet.H08.AlgemeneBepalingen

/-!
# Provinciewet, hoofdstuk IX: de bevoegdheid van provinciale staten (art. 143–156, zonder het onderzoek)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Vragen, interpellatie en onderzoek (art. 151–151h) staan in `H09/Onderzoek.lean`; art. 152 lid 4 en 153 staan naast art. 107 in `H08/AlgemeneBepalingen.lean`. Art. 144, 148, 149, 154 en 157 zijn vervallen.
-/

namespace Wetgeving.Provinciewet

open Gemeentewet (Art108_Bevoegdheid)
open WetboekVanStrafrecht (Strafbedreiging BijkomendeStraf Feitsoort)

/-! ## Art. 143 en 145: wie besluit -/

/-- Art. 143 lid 1: provinciale staten stellen verordeningen vast, tenzij de bevoegdheid bij de wet, of door hen krachtens de wet, aan een ander orgaan is toegekend. -/
@[artikel "143" 1]
def art143_lid1_vaststeller (toegekendAan : Option Orgaan) : Orgaan := toegekendAan.getD .staten

/-- Art. 143 lid 2 en 3: de overige eigen bevoegdheden berusten bij provinciale staten; die van medebewind bij gedeputeerde staten, tenzij de wet anders zegt. -/
@[artikel "143" 2, artikel "143" 3]
def art143_overigeBevoegdheid : Art108_Bevoegdheid → Option Orgaan → Orgaan
  | .autonomie, _ => .staten
  | .medebewind, toegekendAan => toegekendAan.getD .gedeputeerdeStaten

/-- Art. 145: provinciale staten maken de verordeningen die zij in het belang van de provincie nodig oordelen, binnen de grens van art. 118. -/
@[artikel "145"]
def art145_magVerordenen (nodigGeoordeeldInBelangVanProvincie inStrijdMetHogereRegeling : Bool) : Bool :=
  nodigGeoordeeldInBelangVanProvincie && art118_verordeningToegestaan true inStrijdMetHogereRegeling

/-! ## Art. 143a en 143b: initiatief en amendement -/

/-- Art. 143a lid 1 en 143b lid 1: één statenlid is genoeg. Een amendement kan alleen op een ontwerp dat op de agenda staat. -/
@[artikel "143a" 1, artikel "143b" 1]
def magIndienen (v : Gemeentewet.Raadsvoorstel) (indieners : Nat) : Bool :=
  match v with
  | .verordening | .ander => decide (0 < indieners)
  | .amendement geagendeerd => geagendeerd && decide (0 < indieners)

/-- Art. 143a lid 2 en 3 en 143b lid 2: alleen aan een ander voorstel dan een verordening of amendement kunnen provinciale staten voorwaarden stellen. -/
@[artikel "143a" 2, artikel "143a" 3, artikel "143b" 2]
def voorwaardenMogelijk : Gemeentewet.Raadsvoorstel → Bool
  | .verordening | .amendement _ => false
  | .ander => true

/-- Art. 143a lid 4: provinciale staten besluiten pas nadat gedeputeerde staten hun wensen en bedenkingen konden geven; voor een amendement geldt dat niet. -/
@[artikel "143a" 4, artikel "143b" 2]
def magBesluitenOver (v : Gemeentewet.Raadsvoorstel) (gedeputeerdeStatenGehoord : Bool) : Bool :=
  match v with
  | .verordening | .ander => gedeputeerdeStatenGehoord
  | .amendement _ => true

/-! ## Art. 146: medewerking van gemeenten en waterschappen -/

/-- Van wie provinciale staten medewerking vorderen (art. 146 lid 1). -/
@[artikel "146" 1]
inductive Medewerker where
  | gemeentebestuur | waterschapsbestuur
  deriving DecidableEq, Repr

/-- Art. 146 lid 1: kan een verordening deze medewerking aan haar uitvoering vragen? Van een waterschap alleen "voor zover het de waterstaat betreft". -/
@[artikel "146" 1]
def art146_magVorderen (inVerordening betreftWaterstaat : Bool) : Medewerker → Bool
  | .gemeentebestuur => inVerordening
  | .waterschapsbestuur => inVerordening && betreftWaterstaat

/-- Art. 146 lid 2: de provincie vergoedt wat ten laste van de gemeenten of waterschappen blijft. -/
@[artikel "146" 2]
def art146_lid2_vergoeding (kosten gedekt : Nat) : Nat := kosten - gedekt

/-- **De provincie kan een gemeente werk opdragen, maar betaalt dan de rekening.** Zo doet het Rijk het ook met de provincie (art. 105 lid 3). Een gemeente heeft tegenover niemand zo'n bevoegdheid. -/
theorem art146_medewerking (v w : Bool) (k g : Nat) : art146_magVorderen v w .gemeentebestuur = v ∧ art146_magVorderen v w .waterschapsbestuur = (v && w) ∧
    art146_lid2_vergoeding k g = art105_lid3_vergoeding .medebewind k g none ∧ art146_lid2_vergoeding k 0 = k := ⟨rfl, rfl, rfl, rfl⟩

/-- **Zo wordt een provinciale taak gemeentelijk medebewind**: art. 124 lid 2 Grondwet laat ook vordering krachtens de wet toe, en art. 146 is die wet. -/
theorem art146_grondwet124 : Grondwet.art124_bevoegd (.medebewind .krachtensWet) = true ∧ Grondwet.art124_bevoegd (.medebewind .geen) = false ∧ art146_magVorderen true false .gemeentebestuur = true := by decide

/-! ## Art. 147: participatie -/

/-- Art. 147 lid 1 en 3: hebben provinciale staten gedaan wat moet? Er is een verordening, met voorwaarden waaronder ingezetenen en maatschappelijke partijen taken kunnen uitvoeren. -/
@[artikel "147" 1, artikel "147" 3]
def art147_volledig (p : Gemeentewet.Participatieregeling) : Bool := p.vastgesteld && p.voorwaardenTaken

/-- Art. 147 lid 2: kiezen zij voor inspraak zonder iets anders te bepalen, dan geldt afdeling 3.4 Awb. -/
@[artikel "147" 2]
def art147_afdeling3_4 (p : Gemeentewet.Participatieregeling) : Bool := p.vastgesteld && p.inspraak && !p.andereProcedure

/-- Art. 147 lid 3: kan een ander deze provinciale taak uitvoeren? Een eigen taak als provinciale staten de uitvoering aan het provinciebestuur opdroegen (a); een gevorderde taak als de andere wet zich niet verzet (b). -/
@[artikel "147" 3]
def art147_lid3_overneembaar (b : Art108_Bevoegdheid) (statenDroegenOp strijdMetAndereWet : Bool) : Bool :=
  if b == .autonomie then statenDroegenOp else !strijdMetAndereWet

/-! ## Art. 150: straf op overtreding -/

/-- Art. 150 lid 1: het hoogste wat provinciale staten kunnen stellen: hechtenis van drie maanden of geldboete van de tweede categorie. -/
@[artikel "150" 1]
def art150_maximum : Strafbedreiging where
  hechtenis := some (.maanden 3)
  geldboete := .categorie .tweede

/-- Art. 150 lid 1: blijft de strafbedreiging binnen het maximum? "Geen andere of zwaardere" straf dan hechtenis of geldboete, dus geen gevangenisstraf; bijkomend is alleen openbaarmaking van de uitspraak toegestaan. -/
@[artikel "150" 1]
def art150_toegestaan (s : Strafbedreiging) (bijkomend : List BijkomendeStraf := []) : Bool :=
  s.gevangenisstraf.isNone && bijkomend.all (· == .openbaarmakingUitspraak) && s.hechtenis.all (fun d => decide (d.inDagen ≤ WetboekVanStrafrecht.maand 3)) &&
    match s.geldboete with
    | .geen => true
    | .categorie c => decide (c.nummer ≤ 2)
    | .bedrag euro => decide (euro ≤ WetboekVanStrafrecht.art23_lid4_bedrag .tweede)

/-- Art. 150 lid 2: de feiten zijn overtredingen. -/
@[artikel "150" 2]
def art150_lid2_feitsoort : Feitsoort := .overtreding

/-- Het maximum zelf mag; een maand meer, een hogere categorie of verbeurdverklaring niet, en gevangenisstraf nooit. -/
theorem art150_grenzen : (∀ g, art150_toegestaan { gevangenisstraf := some g } = false) ∧ art150_toegestaan art150_maximum = true ∧ art150_toegestaan art150_maximum [.openbaarmakingUitspraak] = true ∧ art150_toegestaan { hechtenis := some (.maanden 4) } = false ∧
    art150_toegestaan { geldboete := .categorie .derde } = false ∧ art150_toegestaan {} [.verbeurdverklaring] = false ∧ art150_lid2_feitsoort = .overtreding := by refine ⟨fun g => rfl, by decide⟩

/-! ## Art. 152: overdracht -/

/-- Een bevoegdheid van provinciale staten, voor zover art. 152 er iets over zegt. -/
@[artikel "152" 1, artikel "152" 2, artikel "152" 3]
inductive Statenbevoegdheid where
  /-- Lid 2: een van de bevoegdheden onder a tot en met g, met het artikel dat haar geeft. -/
  | genoemd (artikel : String)
  /-- Lid 2 onder g: de rechten van art. 223 lid 1, of rechten krachtens een andere wet; zij zijn uitgezonderd van het verbod. -/
  | rechten
  /-- Lid 3: een verordening die door strafbepaling of bestuursdwang wordt gehandhaafd; `nadereRegels`: alleen nadere regels over aangewezen onderwerpen. -/
  | gehandhaafdeVerordening (nadereRegels : Bool)
  | overig
  deriving DecidableEq, Repr

/-- Art. 152 lid 2 onder a–g: wat provinciale staten "in ieder geval niet" kunnen overdragen: onderzoek, begroting, jaarrekening, strafstelling, financiële verordeningen, accountants en andere belastingen dan rechten. -/
@[artikel "152" 2]
def art152_lid2_onderdelen : List (Char × List String) :=
  [('a', ["151a", "151g"]), ('b', ["193"]), ('c', ["202"]), ('d', ["150"]), ('e', ["216", "217", "217a"]), ('f', ["217"]), ('g', ["220"])]

/-- Art. 152 lid 1–3: kunnen provinciale staten de bevoegdheid overdragen aan gedeputeerde staten of een eigen bestuurscommissie? -/
@[artikel "152" 1, artikel "152" 2, artikel "152" 3]
def Statenbevoegdheid.overdraagbaar (aardVerzetZich : Bool) : Statenbevoegdheid → Bool
  | .genoemd artikel => !aardVerzetZich && !art152_lid2_onderdelen.any (·.2.contains artikel)
  | .rechten | .overig => !aardVerzetZich
  | .gehandhaafdeVerordening nadereRegels => !aardVerzetZich && nadereRegels

/-- Niets uit lid 2 kan worden overgedragen, en bij een gehandhaafde verordening alleen de nadere regels. De aard van de bevoegdheid kan altijd in de weg staan. -/
theorem art152_grenzen (n : Bool) (b : Statenbevoegdheid) : (art152_lid2_onderdelen.flatMap (·.2)).all (fun a => !(Statenbevoegdheid.genoemd a).overdraagbaar false) = true ∧
    (Statenbevoegdheid.gehandhaafdeVerordening n).overdraagbaar false = n ∧ Statenbevoegdheid.rechten.overdraagbaar false = true ∧ Statenbevoegdheid.overig.overdraagbaar false = true ∧ b.overdraagbaar true = false := by
  refine ⟨by decide, by cases n <;> rfl, rfl, rfl, by cases b <;> rfl⟩

/-- **Begroting (193), jaarrekening (202), straf (150), onderzoek (151a en 151g), financiële verordeningen (216, 217 en 217a) en belastingen (220) houden provinciale staten zelf.** Het maken van een gewone verordening (145) kan wel weg. -/
theorem art152_blijftBijStaten : ["193", "202", "150", "151a", "151g", "216", "217", "217a", "220"].map (fun a => (Statenbevoegdheid.genoemd a).overdraagbaar false) = List.replicate 9 false ∧ (Statenbevoegdheid.genoemd "145").overdraagbaar false = true ∧
    art152_lid2_onderdelen.map (·.1) = ['a', 'b', 'c', 'd', 'e', 'f', 'g'] := by decide

/-- **De rekenkamer ontbreekt op de lijst.** Een raad kan het instellen van de rekenkamer in geen geval overdragen (art. 156 lid 2 onder a Gemeentewet); art. 152 lid 2 noemt art. 79a niet, zodat alleen de aard van de bevoegdheid
overdracht aan gedeputeerde staten, die door haar worden gecontroleerd, tegenhoudt. -/
theorem art152_rekenkamerOntbreekt (a : Bool) : (Statenbevoegdheid.genoemd "79a").overdraagbaar a = !a ∧ Gemeentewet.art156_lid2_onderdelen.any (·.2.1.contains "81a") = true ∧
    art152_lid2_onderdelen.length = 7 ∧ Gemeentewet.art156_lid2_onderdelen.length = 8 := by cases a <;> decide

/-- **Precariobelasting mag een raad aan het college overlaten, provinciale staten niet aan gedeputeerde staten**: art. 152 lid 2 onder g zondert alleen rechten uit. -/
theorem art152_precario : (Statenbevoegdheid.genoemd "220").overdraagbaar false = false ∧ Gemeentewet.Art156_Heffing.precariobelasting.overdraagbaar = true := by decide

/-! ## Art. 155 en 156: waterstaat en naam -/

/-- Art. 155: gaat de verordening naar de minister wie het aangaat? Als zij geheel of in hoofdzaak over de waterstaat gaat. -/
@[artikel "155"]
def art155_naarMinister (geheelOfInHoofdzaakWaterstaat : Bool) : Option Minister := if geheelOfInHoofdzaakWaterstaat then some .wieHetAangaat else none

/-- Een waterverordening gaat naar de vakminister, een verordening over vergoedingen naar die van BZK (art. 95). -/
theorem art155_welkeMinister : art155_naarMinister true = some .wieHetAangaat ∧ art155_naarMinister false = none ∧ (Gemeentewet.Minister.wieHetAangaat : Minister) ≠ .onzeMinister := by decide

/-- Art. 156: het besluit van provinciale staten over de naam van de provincie: ter kennis van de minister, met een ingangsdatum minstens een jaar na het besluit. -/
@[artikel "156" 1, artikel "156" 2, artikel "156" 3]
def art156_geldig (door : Orgaan) (besluit ingang : Datum) (gemeldAanMinister : Bool) : Bool := door == .staten && gemeldAanMinister && decide (Kalender.jarenLater besluit.nr 1 ≤ ingang.nr)

/-- **Een provincie kan zelf een andere naam kiezen**, zonder wet, maar niet van vandaag op morgen. -/
theorem art156_naam (o : Orgaan) (g : Bool) : art156_geldig o ⟨2026, 12, 26⟩ ⟨2027, 12, 26⟩ g = (o == .staten && g) ∧ art156_geldig .staten ⟨2026, 12, 26⟩ ⟨2027, 12, 25⟩ true = false := by
  cases o <;> cases g <;> decide +kernel

end Wetgeving.Provinciewet
