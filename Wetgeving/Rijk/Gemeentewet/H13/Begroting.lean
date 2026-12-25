import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Goedkeuring

/-!
# Gemeentewet, hoofdstuk XIII: de begroting en haar goedkeuring (art. 189–195, 203 en 205–211)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

Bedragen zijn in hele euro's.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 189: evenwicht en bindende bedragen -/

/-- De begroting van één jaar, of een jaar uit de meerjarenraming (art. 189 lid 2 en 190 lid 1). -/
@[artikel "189" 2, artikel "190" 1]
structure Begrotingsjaar where
  structureleBaten : Nat
  structureleLasten : Nat
  /-- De ramingen zijn volledig, realistisch en haalbaar. -/
  reeel : Bool
  deriving DecidableEq, Repr

/-- Art. 189 lid 2: "structureel en reëel in evenwicht". Interpretatiekeuze: de structurele lasten zijn gedekt door structurele baten; de
wet omschrijft het begrip niet. Een sluitend totaal door eenmalige baten is dus niet genoeg. -/
@[artikel "189" 2]
def Begrotingsjaar.inEvenwicht (b : Begrotingsjaar) : Bool := decide (b.structureleLasten ≤ b.structureleBaten) && b.reeel

/-- De begroting met de meerjarenraming. -/
@[artikel "189" 1, artikel "189" 4, artikel "190" 1]
structure Begroting where
  /-- Art. 189 lid 4: het begrotingsjaar is het kalenderjaar. -/
  jaar : Nat
  dit : Begrotingsjaar
  /-- Art. 190 lid 1: de raming voor ten minste drie volgende jaren. -/
  volgende : List Begrotingsjaar
  deriving DecidableEq, Repr

/-- Art. 189 lid 2 en 203 lid 1: aannemelijk is dat het evenwicht in de eerstvolgende jaren tot stand komt. Interpretatiekeuze: dat
blijkt uit de meerjarenraming als het laatste jaar daarvan in evenwicht is. -/
@[artikel "189" 2, artikel "203" 1]
def Begroting.herstelAannemelijk (b : Begroting) : Bool := b.volgende.getLast?.any (·.inEvenwicht)

/-- Art. 189 lid 2: de raad mag deze begroting zo vaststellen. -/
@[artikel "189" 2]
def Begroting.evenwichtVoldoet (b : Begroting) : Bool := b.dit.inEvenwicht || b.herstelAannemelijk

/-- Art. 190 lid 1: het ontwerp is compleet. -/
@[artikel "190" 1]
def Begroting.ontwerpCompleet (b : Begroting) (toelichting : Bool) : Bool := toelichting && decide (3 ≤ b.volgende.length)

/-- Art. 189 lid 1 en 3: lasten kunnen worden genomen tot het bedrag op de begroting, behalve met toestemming (art. 208) of bij dringende
spoed (art. 209). -/
@[artikel "189" 1, artikel "189" 3]
def art189_lid3_magLasten (begroot alGenomen nieuw : Nat) (toestemmingOfSpoed : Bool) : Bool :=
  toestemmingOfSpoed || decide (alGenomen + nieuw ≤ begroot)

/-! ## Art. 190–192: van ontwerp tot inzending -/

/-- De weg van een begroting (art. 190–192). -/
@[artikel "190", artikel "191", artikel "192"]
structure Begrotingsprocedure where
  begroting : Begroting
  /-- Art. 190 lid 2: de openbare kennisgeving van de terinzagelegging. -/
  kennisgeving : Datum
  /-- De eerste dag van de beraadslaging. -/
  beraadslaging : Datum
  vaststelling : Datum
  inzending : Datum
  deriving DecidableEq, Repr

/-- Art. 190 lid 3, 192 lid 2 en 197 lid 3: beraadslagen mag niet eerder dan twee weken na de openbare kennisgeving. Alleen bij een
begrotingswijziging mag dat bij dringende spoed eerder. -/
@[artikel "190" 2, artikel "190" 3, artikel "192" 2]
def beraadslagingToegestaan (kennisgeving beraadslaging : Dag) (wijzigingMetDringendeSpoed : Bool := false) : Bool :=
  wijzigingMetDringendeSpoed || decide (kennisgeving + weken 2 ≤ beraadslaging)

/-- Art. 191 lid 1: vastgesteld in het jaar vóór het begrotingsjaar. -/
@[artikel "191" 1]
def Begrotingsprocedure.tijdigVastgesteld (p : Begrotingsprocedure) : Bool := p.vaststelling.jaar + 1 == p.begroting.jaar

/-- Art. 191 lid 2: de laatste dag van inzending aan gedeputeerde staten: twee weken na de vaststelling, en in elk geval 14 november. -/
@[artikel "191" 2]
def Begrotingsprocedure.inzendenUiterlijk (p : Begrotingsprocedure) : Dag :=
  min (p.vaststelling.nr + weken 2) (Datum.nr ⟨p.begroting.jaar - 1, 11, 14⟩)

/-- Art. 191 lid 2: op tijd ingezonden. -/
@[artikel "191" 2]
def Begrotingsprocedure.tijdigIngezonden (p : Begrotingsprocedure) : Bool :=
  decide (p.vaststelling.nr ≤ p.inzending.nr) && decide (p.inzending.nr ≤ p.inzendenUiterlijk)

/-- Stelt de raad de begroting na 14 november vast, dan kan het college haar niet meer op tijd inzenden, hoewel de raad binnen de termijn
van lid 1 blijft. -/
theorem Begrotingsprocedure.laatIsTeLaat (p : Begrotingsprocedure) (h : Datum.nr ⟨p.begroting.jaar - 1, 11, 14⟩ < p.vaststelling.nr) :
    p.tijdigIngezonden = false := by
  cases hc : p.tijdigIngezonden
  · rfl
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    have h3 := Nat.le_trans (of_decide_eq_true h1) (Nat.le_trans (of_decide_eq_true h2) (Nat.min_le_right _ _))
    exact absurd (Nat.lt_of_lt_of_le h h3) (Nat.lt_irrefl _)

/-- Art. 192 lid 1: wijzigen kan tot en met de laatste dag van het begrotingsjaar. -/
@[artikel "192" 1]
def art192_magWijzigen (begrotingsjaar : Nat) (besluit : Datum) : Bool := decide (besluit.nr ≤ Datum.nr ⟨begrotingsjaar, 12, 31⟩)

/-! ## Art. 193–195: verplichte uitgaven -/

/-- De verplichte uitgaven (art. 193). -/
@[artikel "193"]
inductive VerplichteUitgave where
  /-- a: rente, aflossing en andere opeisbare schulden. -/
  | schulden
  /-- b: bij of krachtens de wet opgelegd (art. 187). -/
  | opgelegd
  /-- c: medebewind, voor zover niet ten laste van anderen. -/
  | medebewind
  deriving DecidableEq, Repr

/-- De posten waaruit gedeputeerde staten een verplichte uitgave dekken (art. 194 lid 2). -/
@[artikel "194" 2]
structure Dekkingsruimte where
  onvoorzien : Nat
  nietVerplicht : Nat
  deriving DecidableEq, Repr

/-- Art. 194 lid 1 en 2: gedeputeerde staten brengen de uitgave op de begroting. Voorziet de raad niet in dekking, dan verminderen zij
eerst de post onvoorzien, en alleen als die niet genoeg is andere niet-verplichte uitgaven. -/
@[artikel "194" 1, artikel "194" 2]
def Dekkingsruimte.dek (r : Dekkingsruimte) (tekort : Nat) : Dekkingsruimte :=
  ⟨r.onvoorzien - tekort, r.nietVerplicht - (tekort - r.onvoorzien)⟩

example : ({ onvoorzien := 100, nietVerplicht := 900 } : Dekkingsruimte).dek 60 = ⟨40, 900⟩ ∧
    ({ onvoorzien := 100, nietVerplicht := 900 } : Dekkingsruimte).dek 250 = ⟨0, 750⟩ := by decide

/-- Zolang er genoeg niet-verplichte uitgaven zijn, blijft het totaal van de begroting gelijk. -/
theorem Dekkingsruimte.dek_sluit (r : Dekkingsruimte) (t : Nat) (h : t ≤ r.onvoorzien + r.nietVerplicht) :
    (r.dek t).onvoorzien + (r.dek t).nietVerplicht + t = r.onvoorzien + r.nietVerplicht := by
  simp only [dek]; omega

/-- Art. 195: gedeputeerde staten kunnen de betaling van een verplichte uitgave die op de begroting staat, zelf opdragen. -/
@[artikel "195"]
def art195_magOpdragen (verplichteUitgave opBegroting nodig : Bool) : Bool := verplichteUitgave && opBegroting && nodig

/-! ## Art. 203–205: wanneer goedkeuring nodig is -/

/-- Wat gedeputeerde staten over de begroting vaststellen (art. 203). -/
@[artikel "203"]
structure Toezichtoordeel where
  /-- Lid 1: naar hun oordeel in evenwicht. -/
  inEvenwicht : Bool
  /-- Lid 1: herstel is aannemelijk volgens de meerjarenraming. -/
  herstelAannemelijk : Bool
  /-- Lid 1: de dag van de mededeling. -/
  mededeling : Option Datum := none
  /-- Lid 2 onder a: de begroting is te laat ingezonden (art. 191). -/
  begrotingTeLaat : Bool := false
  /-- Lid 2 onder b: de jaarrekening van twee jaar terug is te laat ingezonden (art. 200). -/
  jaarrekeningTeLaat : Bool := false
  /-- Lid 2 en 3: de dag van de bekendmaking van een besluit om de begroting onder goedkeuring te brengen. -/
  besluit : Option Datum := none
  /-- Lid 5: de dag waarop zij het besluit van lid 1 introkken. -/
  ingetrokken : Option Datum := none
  deriving DecidableEq, Repr

/-- Gebeurde het vóór het begrotingsjaar? -/
def voorAanvang (jaar : Nat) (d : Option Datum) : Bool := d.any fun d => decide (d.jaar < jaar)

/-- Art. 203 lid 1, 2, 4 en 5: is goedkeuring nodig op deze dag? Wegens het evenwicht van rechtswege, wegens te late stukken als
gedeputeerde staten dat besluiten; in beide gevallen alleen met bericht vóór 1 januari. -/
@[artikel "203" 1, artikel "203" 2, artikel "203" 3, artikel "203" 4, artikel "203" 5]
def Toezichtoordeel.goedkeuringNodig (o : Toezichtoordeel) (jaar : Nat) (dag : Datum) : Bool :=
  (!o.inEvenwicht && !o.herstelAannemelijk && voorAanvang jaar o.mededeling && !o.ingetrokken.any (fun d => decide (d.nr ≤ dag.nr))) ||
    ((o.begrotingTeLaat || o.jaarrekeningTeLaat) && voorAanvang jaar o.besluit)

/-- Zwijgen gedeputeerde staten tot 1 januari, dan is geen goedkeuring nodig, hoe slecht de begroting ook is. -/
theorem Toezichtoordeel.zwijgenIsVrij (o : Toezichtoordeel) (j : Nat) (d : Datum) (h1 : o.mededeling = none) (h2 : o.besluit = none) :
    o.goedkeuringNodig j d = false := by simp [goedkeuringNodig, h1, h2, voorAanvang]

/-- Een begroting die op tijd en in evenwicht is, kan niet onder goedkeuring worden gebracht, als ook de oude jaarrekening op tijd was. -/
theorem Toezichtoordeel.inOrdeIsVrij (o : Toezichtoordeel) (j : Nat) (d : Datum) (h1 : o.inEvenwicht = true)
    (h2 : o.begrotingTeLaat = false) (h3 : o.jaarrekeningTeLaat = false) : o.goedkeuringNodig j d = false := by
  simp [goedkeuringNodig, h1, h2, h3]

/-- Art. 205 lid 1: de laatste dag waarop gedeputeerde staten de minister inlichten: een maand na de aanvang van het begrotingsjaar.
Lid 2: bij de aanvang van het jaar staat in de Staatscourant welke gemeenten het betreft. -/
@[artikel "205" 1, artikel "205" 2]
def art205_uiterlijk (jaar : Nat) : Option Dag := AlgemeneTermijnenwet.einddag (Datum.nr ⟨jaar, 1, 1⟩) (.maanden 1)

/-! ## Art. 206–208: goedkeuring en toestemming -/

/-- Art. 206 en 208 lid 2: goedkeuring onthouden of toestemming weigeren kan alleen wegens strijd met het recht of met het algemene
financiële belang; het gewone algemeen belang is geen grond. -/
@[artikel "206", artikel "208" 2]
def financieleOnthouding (strijdMetRecht strijdMetAlgemeenFinancieelBelang : Bool) : Bool :=
  Awb.Onthouding.toegestaan { strijdMetRecht, wettelijkeGrond := strijdMetAlgemeenFinancieelBelang }

/-- Art. 207 lid 1: vanaf welke dag de termijn van art. 10:31 Awb loopt voor de begroting zelf: het besluit van art. 203 lid 1 of 2 dat zij
goedkeuring nodig heeft, als zij toen al was ingezonden. Komt zij later, dan geldt de gewone regel en telt de inzending. -/
@[artikel "207" 1]
def art207_lid1_begin (ingezonden besluit203 : Dag) : Dag := max ingezonden besluit203

/-- Art. 207 lid 1 met art. 10:31 lid 1 Awb: de laatste dag om over de begroting te beslissen. -/
@[artikel "207" 1]
def art207_lid1_uiterlijk (ingezonden besluit203 : Dag) : Option Dag := Awb.art10_31_uiterlijk (art207_lid1_begin ingezonden besluit203)

/-- Vroeg inzenden verkort de onzekerheid niet: voor een al ingezonden begroting telt alleen de dag van het besluit. -/
theorem art207_lid1_vroegHelptNiet (i i' b : Dag) (h : i ≤ b) (h' : i' ≤ b) :
    art207_lid1_uiterlijk i b = art207_lid1_uiterlijk i' b := by
  simp [art207_lid1_uiterlijk, art207_lid1_begin, Nat.max_eq_right h, Nat.max_eq_right h']

/-- Art. 207 lid 2: vanaf welke dag de termijn van art. 10:31 Awb loopt voor een begrotingswijziging: de aanbieding, of de goedkeuring
van de begroting als die later komt; `none` zolang de begroting niet is goedgekeurd. -/
@[artikel "207" 2]
def art207_lid2_begin (aangeboden : Dag) (begrotingGoedgekeurd : Option Dag) : Option Dag := begrotingGoedgekeurd.map (max aangeboden)

/-- Art. 207 lid 2 met art. 10:31 lid 1 Awb: de laatste dag om over de wijziging te beslissen. -/
@[artikel "207" 2]
def art207_lid2_uiterlijk (aangeboden : Dag) (begrotingGoedgekeurd : Option Dag) : Option Dag :=
  (art207_lid2_begin aangeboden begrotingGoedgekeurd).bind (Awb.art10_31_uiterlijk ·)

/-- Art. 207 lid 3: gedeputeerde staten kunnen soorten wijzigingen vrijstellen. -/
@[artikel "207" 3]
def art207_lid3_goedkeuringNodig {S : Type} [BEq S] (vrijgesteld : List S) (soort : S) : Bool := !vrijgesteld.contains soort

/-- Een aanvraag om verplichtingen aan te gaan zolang de begroting niet is goedgekeurd (art. 208). -/
@[artikel "208" 1, artikel "208" 3, artikel "208" 5]
structure Toestemmingsaanvraag where
  verzonden : Dag
  /-- Het besluit van gedeputeerde staten, met de dag van verzending. -/
  besluit : Option (Dag × Bool) := none
  /-- Lid 5: de post is tot dit bedrag vrijgesteld. -/
  vrijgesteldTot : Nat := 0
  bedrag : Nat
  deriving DecidableEq, Repr

/-- Art. 208 lid 3: de laatste dag voor het besluit: twee maanden na de verzending. -/
@[artikel "208" 3]
def Toestemmingsaanvraag.uiterlijk (a : Toestemmingsaanvraag) : Option Dag := AlgemeneTermijnenwet.einddag a.verzonden (.maanden 2)

/-- Art. 208 lid 1, 3 en 5: mag de verplichting op deze dag worden aangegaan? Zonder tijdig besluit geldt de toestemming als verleend. -/
@[artikel "208" 1, artikel "208" 3, artikel "208" 5]
def Toestemmingsaanvraag.magAangaan (a : Toestemmingsaanvraag) (dag : Dag) : Bool :=
  decide (a.bedrag ≤ a.vrijgesteldTot) ||
    match a.uiterlijk, a.besluit with
    | none, _ => false
    | some u, none => decide (u < dag)
    | some u, some (d, ja) => if d ≤ u then ja && decide (d ≤ dag) else decide (u < dag)

/-- Een weigering die te laat wordt verzonden, helpt niet meer: de toestemming is er dan al. -/
theorem Toestemmingsaanvraag.teLaatGeweigerd (a : Toestemmingsaanvraag) (u d dag : Dag) (hu : a.uiterlijk = some u)
    (hb : a.besluit = some (d, false)) (hd : u < d) (hdag : u < dag) : a.magAangaan dag = true := by
  have : ¬ d ≤ u := Nat.not_le_of_lt hd
  simp [magAangaan, hu, hb, this, hdag]

/-- Art. 208 lid 4: aan de toestemming kunnen voorschriften worden verbonden; bij goedkeuring kan dat niet (art. 10:29 lid 2 Awb). -/
@[artikel "208" 4]
def voorschriftenMogelijk (toestemming : Bool) : Bool := toestemming

theorem voorschriftenMogelijk_verschil : voorschriftenMogelijk true = true ∧
    Awb.Goedkeuringsbesluit.toegestaan true true .tijdelijkVoorwaardelijkOfIntrekking = false := by decide

/-! ## Art. 209–211: dringende spoed en aansprakelijkheid -/

/-- Een raadsbesluit om wegens dringende spoed een verplichting aan te gaan (art. 209). -/
@[artikel "209" 1, artikel "209" 2]
structure Spoedbesluit where
  dringendeSpoed : Bool
  /-- Lid 2: bij hoofdelijke oproeping, zodat vaststaat wie voor stemde. -/
  hoofdelijk : Bool
  stemming : Stemming
  /-- Lid 1: terstond naar gedeputeerde staten, zo nodig met de begrotingswijziging. -/
  toegezonden : Bool
  deriving DecidableEq, Repr

@[inherit_doc Spoedbesluit, artikel "209" 1, artikel "209" 2]
def Spoedbesluit.geldig (b : Spoedbesluit) : Bool :=
  b.dringendeSpoed && b.hoofdelijk && art32_uitkomst b.stemming == .aangenomen && b.toegezonden

/-- Art. 210 lid 1: wat ieder raadslid dat voor stemde moet betalen als de goedkeuring uitblijft: een gelijk deel, in centen naar boven
afgerond. -/
@[artikel "210" 1]
def Spoedbesluit.deelPerLid (b : Spoedbesluit) (verplichtingInCenten : Nat) : Nat :=
  (verplichtingInCenten + b.stemming.voor - 1) / b.stemming.voor

/-- Er is altijd minstens één raadslid om aansprakelijk te stellen: een aangenomen besluit heeft voorstanders. -/
theorem Spoedbesluit.iemandAansprakelijk (b : Spoedbesluit) (h : b.geldig = true) : 0 < b.stemming.voor := by
  simp only [geldig, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := h.1.2
  cases hm : art30_meerderheid b.stemming
  · exfalso
    unfold art32_uitkomst at h1
    simp only [hm, Bool.false_eq_true, ite_false] at h1
    split at h1
    · exact absurd h1 (by decide)
    · split at h1 <;> exact absurd h1 (by decide)
  · rw [art30_meerderheid_iff] at hm; omega

/-- € 100.000 en twintig voorstemmers: € 5.000 per persoon. -/
example : ({ dringendeSpoed := true, hoofdelijk := true, stemming := ⟨37, 37, 0, 20, 17, 0⟩, toegezonden := true } :
    Spoedbesluit).deelPerLid 10000000 = 500000 := by decide

/-- Art. 210 lid 1 en 2: vanaf wanneer het besluit tot aansprakelijkstelling werkt. Gedeputeerde staten nemen het binnen een maand nadat
de onthouding van goedkeuring onherroepelijk is; het werkt pas na de beroepstermijn of de beslissing op beroep. -/
@[artikel "210" 1, artikel "210" 2]
def art210_werktVanaf (onthoudingOnherroepelijk besluit eindeBeroepstermijn : Dag) (beslissingBeroep : Option (Option Dag)) : Option Dag :=
  if (AlgemeneTermijnenwet.einddag onthoudingOnherroepelijk (.maanden 1)).any (besluit ≤ ·) then
    match beslissingBeroep with
    | none => some (eindeBeroepstermijn + 1)
    | some b => b
  else none

/-- Art. 210 lid 3: niet het college, maar zo nodig de commissaris van de Koning vordert het geld, ten laste van de gemeente. -/
@[artikel "210" 3]
def art210_lid3_eiser (nodig : Bool) : String := if nodig then "commissaris van de Koning" else "gemeente"

/-- Art. 211: is goedkeuring nodig, dan kunnen gedeputeerde staten beslissingen met financiële gevolgen opvragen; het college stuurt ze
binnen twee weken. -/
@[artikel "211"]
def art211_uiterlijk (onderGoedkeuring aangewezen financieleGevolgen : Bool) (beslissing : Dag) : Option Dag :=
  if onderGoedkeuring && aangewezen && financieleGevolgen then AlgemeneTermijnenwet.einddag beslissing (.weken 2) else none

end Wetgeving.Gemeentewet
