import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Dwangbevel
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.VerzuimEnRente
import Wetgeving.Rijk.Omgevingswet.H02.Waterkeringen
import Wetgeving.Rijk.Waterwet.Bijlagen.Dijktrajecten
import Wetgeving.Rijk.Waterwet.H07.Deltafonds

/-!
# Waterwet, art. 7.23–7.26: wie de versterking van de dijken betaalt

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>

Bedragen zijn hele euro's. Welke dijken op dit moment aan welke norm moeten voldoen, staat in het Besluit kwaliteit leefomgeving, dat nog niet in dit project zit.
-/

namespace Wetgeving.Waterwet

/-! ## Art. 7.23: de subsidie -/

/-- Waarom een maatregel nodig is (art. 7.23 lid 1 onder a en 7.24 lid 1). -/
@[artikel "7.23" 1, artikel "7.24" 1]
inductive Aanleiding where
  /-- 1°: een nieuwe omgevingswaarde, of nieuwe regels over de overstromingskans of de monitoring. -/
  | nieuweOmgevingswaarde
  /-- 2°: de overgang van de normen van 31 december 2016 naar bijlage III. -/
  | overgang2017
  /-- 3°: een wijziging van de regels van vóór 2017 zelf. -/
  | wijzigingOudeRegels
  deriving DecidableEq, Repr

vereist Omgevingswet art "20.3" lid 1 voor Aanleiding omdat "1°: regels over de uitvoering van de monitoring"

/-- Art. 7.23 lid 1 onder a en 7.24 lid 1 onder a: naar welk lid van de Omgevingswet de tekst voor de regels over de overstromingskans verwijst: art. 2.15 lid 3. -/
@[artikel "7.23" 1, artikel "7.24" 1]
def regelsOverstromingskansVolgens : String × Nat := ("2.15", 3)

/-- **De wet wijst het verkeerde lid aan.** De regels over het bepalen van de overstromingskans staan in art. 2.15 lid 4 Omgevingswet. Lid 3 gaat over de basisveiligheid in 2050 en draagt niemand op regels te stellen. Letterlijk geeft een nieuwe rekenregel dus geen recht op subsidie. -/
@[verkeerdeVerwijzing in "7.23" lid 1 onder "a", staat Omgevingswet "2.15" lid 3, bedoeld Omgevingswet "2.15" lid 4,
  verkeerdeVerwijzing in "7.24" lid 1 onder "a", staat Omgevingswet "2.15" lid 3, bedoeld Omgevingswet "2.15" lid 4]
theorem verkeerdLid : Omgevingswet.Waterkering.primair.nadereRegels = ("2.15", 4) ∧ regelsOverstromingskansVolgens ≠ Omgevingswet.Waterkering.primair.nadereRegels := by decide

/-- Een aanvraag om subsidie voor een dijkversterking (art. 7.23 lid 1). -/
@[artikel "7.23" 1]
structure Dijksubsidieaanvraag where
  aanvraagVanBeheerder : Bool
  /-- a: de aanleiding; `none`: de maatregel is om een andere reden nodig, zoals achterstallig onderhoud. -/
  aanleiding : Option Aanleiding
  /-- b: voor dat kalenderjaar opgenomen in het programma van de minister. -/
  inProgramma : Bool
  /-- c: geldt voor de dijk een andere parameter (de signaleringswaarde), dan of die is overschreden; `none`: er geldt er geen. -/
  parameterOverschreden : Option Bool
  deriving DecidableEq, Repr

vereist Omgevingswet art "20.1" lid 3 voor Dijksubsidieaanvraag omdat "c: de andere parameter dan een omgevingswaarde"

/-- Art. 7.23 lid 1: moet de minister subsidie verlenen? De eis van onderdeel c geldt niet bij een wijziging van de oude regels (3°). -/
@[artikel "7.23" 1]
def Dijksubsidieaanvraag.recht (a : Dijksubsidieaanvraag) : Bool :=
  a.aanvraagVanBeheerder && a.inProgramma && a.aanleiding.any fun x => x == .wijzigingOudeRegels || a.parameterOverschreden.getD true

/-- **Subsidie is een recht, geen gunst, maar niet voor achterstallig onderhoud.** Is de signaleringswaarde nog niet overschreden, dan is er alleen recht als de oude regels zijn gewijzigd. -/
theorem dijksubsidie_eisen (v p s : Bool) (x : Aanleiding) (o : Option Bool) : (Dijksubsidieaanvraag.mk v none p o).recht = false ∧ (Dijksubsidieaanvraag.mk v (some x) p none).recht = (v && p) ∧
    (Dijksubsidieaanvraag.mk v (some x) p (some s)).recht = (v && p && (x == .wijzigingOudeRegels || s)) := by cases v <;> cases p <;> cases s <;> cases x <;> simp [Dijksubsidieaanvraag.recht]

/-- De soort maatregel, voor de hoogte van de subsidie (art. 7.23 lid 2 en 5). -/
@[artikel "7.23" 2, artikel "7.23" 5]
inductive Maatregelsoort where
  /-- Lid 2: negentig procent van de geraamde kosten van een sober en doelmatig ontwerp. -/
  | gewoon
  /-- Lid 5: in een algemene maatregel van bestuur aangewezen: honderd procent van de uitvoeringskosten. -/
  | aangewezen
  deriving DecidableEq, Repr

/-- Art. 7.23 lid 2 en 5: het deel van de kosten dat wordt vergoed, in procenten. -/
@[artikel "7.23" 2, artikel "7.23" 5]
def Maatregelsoort.procent : Maatregelsoort → Nat
  | .gewoon => 90
  | .aangewezen => 100

/-- Art. 7.23 lid 2 en 5: de subsidie in euro. `geraamdSober`: de raming van een sober en doelmatig ontwerp; `uitvoering`: de kosten van uitvoering. -/
@[artikel "7.23" 2, artikel "7.23" 5]
def Maatregelsoort.subsidie (m : Maatregelsoort) (geraamdSober uitvoering : Nat) : Nat := (match m with | .gewoon => geraamdSober | .aangewezen => uitvoering) * m.procent / 100

/-- **Valt een gewone dijkversterking duurder uit, dan betaalt het waterschap dat zelf.** Bij een aangewezen maatregel betaalt het Rijk mee. -/
theorem subsidie_tegenvaller (r u : Nat) : Maatregelsoort.gewoon.subsidie r u = Maatregelsoort.gewoon.subsidie r r ∧ Maatregelsoort.gewoon.subsidie 40000000 50000000 = 36000000 ∧ Maatregelsoort.aangewezen.subsidie r u = u := by
  refine ⟨rfl, by decide, ?_⟩
  simp [Maatregelsoort.subsidie, Maatregelsoort.procent]

/-- Art. 7.23 lid 4: zijn het jaarlijkse programma en de regeling over de kosten goed voorbereid? De waterschapsbesturen moeten zijn gehoord. -/
@[artikel "7.23" 4]
def art7_23_lid4_voorbereid (waterschappenGehoord : Bool) : Bool := waterschappenGehoord

/-! ## Art. 7.24: de bijdrage van de waterschappen -/

/-- De gegevens van één waterschap op de peildatum (art. 7.24 lid 2 en 7.25). -/
@[artikel "7.24" 2, artikel "7.25"]
structure Waterschapsgegevens where
  /-- I: het aantal ingezetenen. -/
  ingezetenen : Nat
  /-- WG: de som van de WOZ-waarden van gebouwde onroerende zaken, in euro. -/
  waarde : Nat
  deriving DecidableEq, Repr

vereist WetWaarderingOnroerendeZaken art "17" voor Waterschapsgegevens omdat "hoofdstuk IV: de vastgestelde waarde"

/-- Het geld dat het Rijk dat jaar voor subsidies in het fonds stort (art. 7.24 lid 2). -/
@[artikel "7.24" 2]
structure Rijksstorting where
  /-- R1: voor aangewezen maatregelen (honderd procent subsidie). -/
  r1 : Nat
  /-- R2: voor de andere maatregelen (negentig procent). -/
  r2 : Nat
  deriving DecidableEq, Repr

/-- De teller van de bijdrage: (5·R1 + 4·R2) · (I·WGT + WG·IT). -/
@[artikel "7.24" 2]
def Rijksstorting.teller (s : Rijksstorting) (g : Waterschapsgegevens) (it wgt : Nat) : Nat := (5 * s.r1 + 4 * s.r2) * (g.ingezetenen * wgt + g.waarde * it)

/-- Art. 7.24 lid 2: B = 0,50 × R1 (I/IT + WG/WGT) + 0,40 × R2 (I/IT + WG/WGT), in hele euro's naar beneden. -/
@[artikel "7.24" 2]
def Rijksstorting.bijdrage (s : Rijksstorting) (g : Waterschapsgegevens) (it wgt : Nat) : Nat := s.teller g it wgt / (10 * it * wgt)

/-- Hulpstelling: een som waarin elk waterschap naar inwoners en naar waarde meetelt, is uit te rekenen met de totalen. -/
theorem som_verdeeld (c a b : Nat) (l : List Waterschapsgegevens) : (l.map fun g => c * (g.ingezetenen * b + g.waarde * a)).sum = c * ((l.map (·.ingezetenen)).sum * b + (l.map (·.waarde)).sum * a) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Nat.add_mul, Nat.mul_add]
    omega

/-- **Samen leggen de waterschappen bij: alles van R1 en tachtig procent van R2.** De formule verdeelt dat naar inwoners en naar de waarde van gebouwen, elk voor de helft. Vermenigvuldigd met vijf keer de noemer staat er: 5·(som van B) = 5·R1 + 4·R2. -/
theorem bijdrage_samen (s : Rijksstorting) (l : List Waterschapsgegevens) : let it := (l.map (·.ingezetenen)).sum; let wgt := (l.map (·.waarde)).sum
    5 * (l.map (s.teller · it wgt)).sum = (5 * s.r1 + 4 * s.r2) * (10 * it * wgt) := by
  intro it wgt
  have h := som_verdeeld (5 * s.r1 + 4 * s.r2) it wgt l
  simp only [Rijksstorting.teller]
  rw [h]
  change 5 * ((5 * s.r1 + 4 * s.r2) * (it * wgt + wgt * it)) = _
  rw [Nat.mul_comm wgt it, show it * wgt + it * wgt = 2 * (it * wgt) by omega, Nat.mul_left_comm (5 * s.r1 + 4 * s.r2) 2, ← Nat.mul_assoc 5 2, Nat.mul_assoc 10 it wgt, Nat.mul_left_comm (5 * s.r1 + 4 * s.r2) 10]

/-- Was er maar één waterschap, dan betaalde dat heel R1 en vier vijfde van R2; twee even grote waterschappen betalen elk de helft. Inwoners en waarde tellen elk voor de helft: wie alle inwoners heeft maar geen gebouwen, betaalt ook de helft. -/
theorem bijdrage_voorbeelden : (Rijksstorting.mk 100 50).bijdrage ⟨10, 1000⟩ 10 1000 = 140 ∧ (Rijksstorting.mk 100 50).bijdrage ⟨5, 500⟩ 10 1000 = 70 ∧ (Rijksstorting.mk 100 50).bijdrage ⟨10, 0⟩ 10 1000 = 70 ∧ (Rijksstorting.mk 100 0).bijdrage ⟨10, 1000⟩ 10 1000 = 100 := by decide

/-- **De rekening van een dijk: vijftig procent Rijk, veertig procent alle waterschappen samen, tien procent het waterschap zelf.** Stort het Rijk de helft van de kosten, dan is dat met de bijdrage van de waterschappen precies de subsidie van negentig procent. Bij een aangewezen maatregel betalen
Rijk en waterschappen elk de helft. `helft`: de helft van de kosten, een vijfvoud. -/
theorem rekening_vijftigVeertigTien (k : Nat) : let helft := 5 * k
    Maatregelsoort.gewoon.subsidie (2 * helft) 0 = helft + 4 * helft / 5 ∧ 2 * helft - Maatregelsoort.gewoon.subsidie (2 * helft) 0 = k ∧ Maatregelsoort.aangewezen.subsidie 0 (2 * helft) = helft + helft := by
  simp only [Maatregelsoort.subsidie, Maatregelsoort.procent]; omega

/-- Art. 7.24 lid 4: het maximum van R1 en R2 samen in euro; `none`: het lid noemt voor dat jaar geen bedrag. `index`: het prijspeil ten opzichte van 2011 volgens de Index Bruto Overheidsinvesteringen, in promille (1000 is geen stijging). -/
@[artikel "7.24" 4]
def art7_24_lid4_maximum (jaar index : Nat) : Option Nat := if jaar < 2014 then none else if jaar == 2014 then some 131000000 else if jaar == 2015 then some 181000000 else some (181000000 * index / 1000)

/-- Art. 7.24 lid 2 en 4: mag met deze bedragen worden gerekend? -/
@[artikel "7.24" 2, artikel "7.24" 4]
def Rijksstorting.binnenMaximum (s : Rijksstorting) (jaar index : Nat) : Bool := (art7_24_lid4_maximum jaar index).all (s.r1 + s.r2 ≤ ·)

/-- In 2015 mocht het Rijk op 181 miljoen euro rekenen, en geen euro meer. Daarna stijgt het bedrag met de prijzen. -/
theorem maximum_grenzen (i : Nat) : (Rijksstorting.mk 100000000 81000000).binnenMaximum 2015 i = true ∧ (Rijksstorting.mk 100000000 81000001).binnenMaximum 2015 i = false ∧ (Rijksstorting.mk 0 131000001).binnenMaximum 2014 i = false ∧ (Rijksstorting.mk 0 131000000).binnenMaximum 2014 i = true ∧
    art7_24_lid4_maximum 2016 1000 = art7_24_lid4_maximum 2015 i ∧ art7_24_lid4_maximum 2027 1300 = some 235300000 ∧ art7_24_lid4_maximum 2013 i = none := by
  simp [Rijksstorting.binnenMaximum, art7_24_lid4_maximum]

/-- Art. 7.24 lid 3: het eerste jaar van de periode van vier jaar waarin `jaar` valt, vanaf 2011. -/
@[artikel "7.24" 3]
def periodeBegin (jaar : Nat) : Nat := 2011 + 4 * ((jaar - 2011) / 4)

/-- Art. 7.24 lid 3: de peildatum voor de bijdrage van `jaar`: 1 januari van het jaar vóór de periode. -/
@[artikel "7.24" 3]
def bijdragePeildatum (jaar : Nat) : Datum := ⟨periodeBegin jaar - 1, 1, 1⟩

/-- Art. 7.25: de laatste dag waarop het dagelijks bestuur de gegevens voor de periode levert: vóór 1 maart van het jaar na dat van de peildatum. -/
@[artikel "7.25"]
def gegevensUiterlijk (jaar : Nat) : Dag := Datum.nr ⟨(bijdragePeildatum jaar).jaar + 1, 3, 1⟩ - 1

/-- Art. 7.26 lid 1: de laatste dag waarop de minister de bijdrage van `jaar` vaststelt: vóór 1 mei. -/
@[artikel "7.26" 1]
def vaststellingUiterlijk (jaar : Nat) : Dag := Datum.nr ⟨jaar, 5, 1⟩ - 1

/-- **In 2027 begint een nieuwe periode: elk waterschap moet uiterlijk 28 februari 2027 melden hoeveel inwoners en welke waarde het op 1 januari 2026 had.** Dat telt dan tot en met 2030. Voor 2026 rekent de minister nog met cijfers van 2022. -/
theorem periode_2027 : [2011, 2014, 2015, 2026, 2027, 2030, 2031].map (fun j => (bijdragePeildatum j).jaar) = [2010, 2010, 2014, 2022, 2026, 2026, 2030] ∧ gegevensUiterlijk 2027 = Datum.nr ⟨2027, 2, 28⟩ ∧ gegevensUiterlijk 2030 = gegevensUiterlijk 2027 ∧ vaststellingUiterlijk 2027 = Datum.nr ⟨2027, 4, 30⟩ := by decide +kernel

/-- De gegevens zijn altijd binnen voordat de minister moet beslissen: in het eerste jaar van een periode heeft hij er 61 dagen voor. -/
theorem gegevens_voorVaststelling (n : Nat) : let j := 2011 + 4 * n
    gegevensUiterlijk j + 61 = vaststellingUiterlijk j := by
  intro j
  have hp : periodeBegin j = j := by simp only [periodeBegin, j]; omega
  have hj : periodeBegin j - 1 + 1 = j := by rw [hp]; simp only [j]; omega
  simp only [gegevensUiterlijk, vaststellingUiterlijk, bijdragePeildatum, hj, Datum.nr, Kalender.dagenVoorMaand]
  generalize Kalender.beginJaar j = b
  cases Kalender.schrikkel j <;> simp <;> omega

/-- Waaraan het geld voor dijksubsidies nog meer mag worden besteed (art. 7.24 lid 5). -/
@[artikel "7.24" 5]
inductive AndereBesteding where
  /-- a: het Rijk voert de maatregel zelf uit. In euro. -/
  | uitgaveRijk (kosten kostenSubsidie : Nat)
  /-- b: andere maatregelen die samen vergelijkbaar beschermen, zoals een hoger gelegen wijk of een evacuatieroute. -/
  | alternatief (vergelijkbaarNiveau duurOfIngrijpend : Bool) (kosten kostenSubsidie : Nat)
  /-- c: een eenmalige subsidie voor een andere dan een primaire kering; `aangewezen`: bij algemene maatregel van bestuur. -/
  | andereKering (k : Omgevingswet.Waterkering) (aangewezen eenmalig : Bool)
  deriving DecidableEq, Repr

/-- Art. 7.24 lid 5: mag het? Nooit duurder dan de subsidie zou zijn. Bij c gaat het om een kering met een omgevingswaarde van de provincie (art. 2.13 lid 1 onder a Omgevingswet). -/
@[artikel "7.24" 5]
def AndereBesteding.mag : AndereBesteding → Bool
  | .uitgaveRijk kosten subsidie => decide (kosten ≤ subsidie)
  | .alternatief vergelijkbaar duur kosten subsidie => vergelijkbaar && duur && decide (kosten ≤ subsidie)
  | .andereKering k aangewezen eenmalig => aangewezen && eenmalig && k == .anderAangewezen

/-- **Een dorp ophogen in plaats van de dijk verzwaren mag, als het even veilig is, niet duurder is en de dijk zelf te duur of te ingrijpend zou zijn.** Een regionale kering kan één keer meedelen; een andere kering van het Rijk niet. -/
theorem andereBesteding_grenzen (v d a e : Bool) (n : Nat) : (AndereBesteding.alternatief v d n n).mag = (v && d) ∧ (AndereBesteding.alternatief v d (n + 1) n).mag = false ∧ (AndereBesteding.uitgaveRijk n n).mag = true ∧ (AndereBesteding.uitgaveRijk (n + 1) n).mag = false ∧
    (AndereBesteding.andereKering .anderAangewezen a e).mag = (a && e) ∧ (AndereBesteding.andereKering .anderVanRijk a e).mag = false ∧ (AndereBesteding.andereKering .primair a e).mag = false ∧ Omgevingswet.Waterkering.anderAangewezen.omgevingswaardeIn = .omgevingsverordening := by
  have h : ¬ n + 1 ≤ n := by omega
  refine ⟨by simp [AndereBesteding.mag], by simp [AndereBesteding.mag], by simp [AndereBesteding.mag], by simp [AndereBesteding.mag], ?_, ?_, ?_, rfl⟩ <;> cases a <;> cases e <;> rfl

/-- Art. 7.24 lid 2: het lid waarmee R1 en R2 naar art. 7.22c verwijzen: "artikel 7.22c, eerste lid, onder a of b". -/
@[artikel "7.24" 2]
def lidVan7_22c : Option Nat := some 1

/-- Hoeveel genummerde leden art. 7.22c heeft: geen, alleen de onderdelen a tot en met d. -/
@[artikel "7.22c"]
def aantalLeden7_22c : Nat := 0

/-- **De formule verwijst naar een lid dat er niet is.** Bedoeld is art. 7.22c onder a of b. De waterschappen moeten bij het programma zijn gehoord. -/
@[verkeerdeVerwijzing in "7.24" lid 2, staat "7.22c" lid 1, bedoeld "7.22c"]
theorem lid_bestaatNiet (g : Bool) : lidVan7_22c.any (· ≤ aantalLeden7_22c) = false ∧ art7_23_lid4_voorbereid g = g := ⟨by decide, rfl⟩

/-! ## Art. 7.26: vaststellen, wijzigen en innen -/

/-- Art. 7.26 lid 2: wat het waterschap uiteindelijk moet betalen: het nieuwe bedrag als de slotwet van de begroting tot wijziging aanleiding geeft, anders het eerste. -/
@[artikel "7.26" 2]
def bijdrageNaSlotwet (vastgesteld : Nat) (volgensSlotwet : Option Nat) : Nat := volgensSlotwet.getD vastgesteld

/-- Art. 7.26 lid 3: de rente over wat na de slotwet moet worden bij- of terugbetaald: er is geen wettelijke rente, dus dit is een andere regeling als bedoeld in art. 4:103 Awb. -/
@[artikel "7.26" 3]
def renteNaSlotwet (g : Awb.Rentegrond) (s : Awb.Schuldenaar) (berekend : Nat) : Nat := Awb.verschuldigdeRente g s berekend false true

/-- **Na de slotwet betaalt niemand rente, ook het Rijk niet als het te veel had gevraagd.** Volgens de Awb zou het Rijk die rente wel verschuldigd zijn. -/
theorem slotwet_geenRente (g : Awb.Rentegrond) (s : Awb.Schuldenaar) (b v n : Nat) (d : Dag) (h : 10 ≤ b) : renteNaSlotwet g s b = 0 ∧ Awb.verschuldigdeRente (.teVeelBetaald d) s b false false = b ∧ bijdrageNaSlotwet v (some n) = n ∧ bijdrageNaSlotwet v none = v := by
  have : ¬ b < 10 := by omega
  refine ⟨by simp [renteNaSlotwet, Awb.verschuldigdeRente], ?_, rfl, rfl⟩
  simp [Awb.verschuldigdeRente, Awb.Rentegrond.schuldenaar, Awb.art4_98_lid2_drempel, this]

/-- Art. 7.26 lid 4: de invordering bij dwangbevel. De wet kent de bevoegdheid toe (art. 4:115 Awb); een aanmaning blijft nodig. -/
@[artikel "7.26" 4]
def dwangbevelBijdrage (eindeAanmaning volledigBetaald : Option Dag) : Awb.Art4_117_Feiten := { bijWetToegekend := true, eindeAanmaning, volledigBetaald }

/-- Art. 7.26 lid 5: de verrekening van een terug te betalen bedrag met een bijdrage. `zelfdeWaterschap` en `anderJaar`: alleen dan geeft het lid de bevoegdheid. -/
@[artikel "7.26" 5]
def verrekeningBijdrage (zelfdeWaterschap anderJaar : Bool) (terugTeBetalen teVorderen : Nat) : Awb.Art4_93_Verrekening := { bijVoorschrift := zelfdeWaterschap && anderJaar, vorderingEnBedragVermeld := true, geldschuld := terugTeBetalen, vordering := teVorderen }

/-- **De minister kan een waterschap een dwangbevel sturen, maar pas na een aanmaning**, en kan verrekenen met een ander jaar van hetzelfde waterschap, niet met de schuld van een buurwaterschap. -/
theorem innen_grenzen (nu e : Dag) (j z : Bool) (t v : Nat) : (dwangbevelBijdrage none none).magUitvaardigen nu = false ∧ (dwangbevelBijdrage (some e) none).magUitvaardigen nu = decide (e < nu) ∧ (dwangbevelBijdrage (some e) (some nu)).magUitvaardigen nu = false ∧
    (verrekeningBijdrage true true t v).bedrag = min t v ∧ (verrekeningBijdrage false j t v).bedrag = 0 ∧ (verrekeningBijdrage z false t v).bedrag = 0 := by
  refine ⟨by simp [dwangbevelBijdrage, Awb.Art4_117_Feiten.magUitvaardigen], by simp [dwangbevelBijdrage, Awb.Art4_117_Feiten.magUitvaardigen], by simp [dwangbevelBijdrage, Awb.Art4_117_Feiten.magUitvaardigen], by simp [verrekeningBijdrage, Awb.Art4_93_Verrekening.bedrag], by simp [verrekeningBijdrage, Awb.Art4_93_Verrekening.bedrag], by simp [verrekeningBijdrage, Awb.Art4_93_Verrekening.bedrag]⟩

end Wetgeving.Waterwet
