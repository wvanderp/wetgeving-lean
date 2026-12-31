import Basis.Verwijzing
import Basis.Tijd

/-!
# Burgerlijk Wetboek Boek 1: curatele en beëindiging van gezag

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>
Voor "ontzetting" de laatste toestand van vóór 2015 (`BWBR0002656_2014-11-01_0.xml`).

APV 3:7 lid 1 onder a en b: de exploitant of beheerder "staat onder curatele" of "is ontzet uit
het ouderlijk gezag of de voogdij". Het geldende BW kent geen ontzetting meer, alleen
**beëindiging** van het gezag van een ouder (1:266) of van de voogdij (1:327). Zie
`ontzet_letterlijk` en `ontzet_ruim`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Curatele (1:378, 1:381, 1:384, 1:389) -/

/-- Art. 1:378 lid 1: de gronden. Iemand kan om allebei onder curatele staan; zie `bepalendeGrond`. -/
@[artikel "1:378" 1]
inductive Art1_378_Grond where
  /-- Onder a: lichamelijke of geestelijke toestand. -/
  | toestand
  /-- Onder b: gewoonte van drank- of drugsmisbruik. -/
  | drankOfDrugs
  deriving DecidableEq, Repr

/-- Beide gronden samen: dan gelden de beperkingen van de toestand, want art. 1:38 vraagt de kantonrechter van ieder die (ook) daarom onder curatele staat. Andere lezing: art. 1:382 laat ook hem
bekwaam, omdat hij ook wegens misbruik onder curatele staat. -/
@[artikel "1:378" 1, artikel "1:382"]
def bepalendeGrond (gronden : List Art1_378_Grond) : Option Art1_378_Grond := if gronden.contains .toestand then some .toestand else gronden.head?

/-- **Wie naast zijn verslaving dementie heeft, valt onder de strengere regels van de toestand**, in welke volgorde de rechter de gronden ook noemt. -/
theorem art1_378_beideGronden : bepalendeGrond [.drankOfDrugs, .toestand] = some .toestand ∧ bepalendeGrond [.toestand, .drankOfDrugs] = some .toestand ∧
    bepalendeGrond [.drankOfDrugs] = some .drankOfDrugs := by decide

/-- De feiten bij een verzoek om curatele. -/
@[artikel "1:378" 1, artikel "1:378" 2]
structure Curatelefeiten where
  /-- Meerderjarig op de dag van de uitspraak. -/
  meerderjarig : Bool := true
  /-- De gronden waarvan het tekortschieten of het gevaar "het gevolg" is. -/
  gronden : List Art1_378_Grond
  /-- Hij neemt "tijdelijk of duurzaam zijn belangen niet behoorlijk" waar. -/
  belangenNietBehoorlijk : Bool := false
  eigenVeiligheidInGevaar : Bool := false
  veiligheidAnderenInGevaar : Bool := false
  /-- Een "meer passende en minder verstrekkende voorziening" behartigt zijn belangen voldoende. -/
  lichtereVoorzieningVolstaat : Bool := false
  /-- Lid 2: bij een minderjarige is te verwachten dat dit alles zo is als hij meerderjarig wordt. -/
  verwachtBijMeerderjarigheid : Bool := false
  deriving DecidableEq, Repr

/-- De toestand van lid 1, los van de leeftijd. -/
@[artikel "1:378" 1]
def Curatelefeiten.toestandVanLid1 (f : Curatelefeiten) : Bool :=
  !f.gronden.isEmpty && (f.belangenNietBehoorlijk || f.eigenVeiligheidInGevaar || f.veiligheidAnderenInGevaar) && !f.lichtereVoorzieningVolstaat

/-- Art. 1:378 lid 1: de kantonrechter kan een meerderjarige onder curatele stellen. Een van de drie gevolgen is genoeg. -/
@[artikel "1:378" 1]
def art1_378_lid1_kan (f : Curatelefeiten) : Bool := f.meerderjarig && f.toestandVanLid1

/-- Art. 1:378 lid 2: bij een minderjarige kan het "reeds voor de meerderjarigheid", als de toestand van lid 1 dan te verwachten is. -/
@[artikel "1:378" 2]
def art1_378_lid2_kan (f : Curatelefeiten) : Bool := !f.meerderjarig && f.verwachtBijMeerderjarigheid && f.toestandVanLid1

/-- **Wie alleen voor anderen gevaarlijk is, kan onder curatele komen, een minderjarige alleen vooruit.** Volstaat een bewind of mentorschap, dan kan het nooit. -/
theorem art1_378_wie (f : Curatelefeiten) : art1_378_lid1_kan { gronden := [.toestand], veiligheidAnderenInGevaar := true } = true ∧
    art1_378_lid1_kan { f with meerderjarig := false } = false ∧ art1_378_lid2_kan { f with meerderjarig := false, verwachtBijMeerderjarigheid := false } = false ∧
    (f.lichtereVoorzieningVolstaat = true → art1_378_lid1_kan f = false ∧ art1_378_lid2_kan f = false) := by
  refine ⟨by decide, by simp [art1_378_lid1_kan], by simp [art1_378_lid2_kan], fun h => ?_⟩
  simp [art1_378_lid1_kan, art1_378_lid2_kan, Curatelefeiten.toestandVanLid1, h]

/-- **Elk van de drie gevolgen is op zichzelf genoeg**: zijn belangen niet behoorlijk waarnemen, de eigen veiligheid of die van anderen in gevaar brengen. Zonder een grond van lid 1 onder a of b telt geen ervan. -/
theorem art1_378_eenGevolg (g : Art1_378_Grond) (b e a : Bool) : (Curatelefeiten.toestandVanLid1 { gronden := [g], belangenNietBehoorlijk := b, eigenVeiligheidInGevaar := e, veiligheidAnderenInGevaar := a }) = (b || e || a) ∧
    Curatelefeiten.toestandVanLid1 { gronden := [], belangenNietBehoorlijk := b, eigenVeiligheidInGevaar := e, veiligheidAnderenInGevaar := a } = false := by simp [Curatelefeiten.toestandVanLid1]

/-- Een uitgesproken curatele. -/
structure Curatele where
  uitgesproken : Dag
  /-- Art. 1:378 lid 2: uitgesproken voor de meerderjarigheid; de dag van meerderjarigheid. -/
  meerderjarigOp : Option Dag := none
  /-- Art. 1:389 lid 1 onder a: de dag waarop de bepaalde tijdsduur is verstreken. -/
  tijdsduurTot : Option Dag := none
  /-- Art. 1:389 lid 1 onder c of lid 2: de dag waarop vervanging door bewind of mentorschap, of
  opheffing, werkt. -/
  vervangenOfOpgeheven : Option Dag := none
  /-- Art. 1:384: de dag van de uitspraak in hoger beroep of cassatie die de curatele vernietigt en het verzoek alsnog afwijst. -/
  vernietigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:381 lid 1: de curatele werkt met ingang van de dag van de uitspraak, of van de
meerderjarigheid als zij eerder is uitgesproken. -/
@[artikel "1:381" 1]
def art1_381_lid1_werktVanaf (c : Curatele) : Dag :=
  match c.meerderjarigOp with
  | some d => max d c.uitgesproken
  | none => c.uitgesproken

/-- **Koppelpunt APV 3:7 lid 1 onder a** (en Alcoholwet art. 8 lid 1 onder c): de levende
persoon staat op dag `t` onder curatele (1:381, 1:384 en 1:389). Een vernietiging telt vanaf de dag van die uitspraak. -/
@[artikel "1:381"]
def art1_381_onderCuratele (c : Curatele) (t : Dag) : Bool :=
  decide (art1_381_lid1_werktVanaf c ≤ t) &&
    c.tijdsduurTot.all (fun e => decide (t < e)) &&
    c.vervangenOfOpgeheven.all (fun e => decide (t < e)) && c.vernietigd.all (fun e => decide (t < e))

def staatOnderCuratele (cs : List Curatele) (t : Dag) : Bool :=
  cs.any (art1_381_onderCuratele · t)

/-- Na opheffing staat niemand meer onder die curatele: APV 3:7 lid 1 onder a kijkt naar nu. -/
theorem art1_389_naOpheffing (c : Curatele) (e t : Dag) (h : c.vervangenOfOpgeheven = some e)
    (ht : e ≤ t) : art1_381_onderCuratele c t = false := by
  simp [art1_381_onderCuratele, h, Nat.not_lt.mpr ht]

/-- **Vernietigt het gerechtshof de curatele, dan staat hij er vanaf die dag niet meer onder**, ook niet voor het gezag (art. 1:246) of een vergunning. -/
theorem art1_384_naVernietiging (c : Curatele) (e t : Dag) (h : c.vernietigd = some e) (ht : e ≤ t) : art1_381_onderCuratele c t = false := by
  simp [art1_381_onderCuratele, h, Nat.not_lt.mpr ht]

/-! ## Gezag (1:245, 1:266, 1:327) -/

/-- Art. 1:245 lid 2 en 3: gezag is ouderlijk gezag (door een ouder) of voogdij (door een
ander). -/
@[artikel "1:245" 2]
inductive Gezag where
  | ouderlijkGezag
  | voogdij
  deriving DecidableEq, Repr

@[artikel "1:245" 3]
def art1_245_lid3_gezag (isOuder : Bool) : Gezag := if isOuder then .ouderlijkGezag else .voogdij

/-- De feiten voor de gronden van 1:266 lid 1 en 1:327. -/
structure Beeindigingsfeiten where
  /-- Onder a: de minderjarige wordt ernstig in zijn ontwikkeling bedreigd. -/
  ernstigBedreigd : Bool
  /-- Onder a: niet in staat de verantwoordelijkheid te dragen binnen een aanvaardbare termijn. -/
  nietInStaatBinnenTermijn : Bool
  /-- Onder b. -/
  gezagMisbruikt : Bool
  /-- 1:327 onder c: de vereiste beginseltoestemming (Wobka art. 2) ontbreekt. -/
  beginseltoestemmingOntbreekt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:266 lid 1 (ouder) en 1:327 (voogd, natuurlijk persoon): de rechtbank kan beëindigen. -/
@[artikel "1:266", artikel "1:327"]
def art1_266_327_kanBeeindigen (g : Gezag) (f : Beeindigingsfeiten) : Bool :=
  (f.ernstigBedreigd && f.nietInStaatBinnenTermijn) || f.gezagMisbruikt ||
    (g == .voogdij && f.beginseltoestemmingOntbreekt)

/-- **Alleen een voogd kan het gezag verliezen omdat de beginseltoestemming ontbreekt** (art. 1:327 onder c); voor een ouder bestaat die grond niet. Zonder grond houdt ook een voogd het gezag. -/
theorem art1_327_beginseltoestemming (b : Bool) : art1_266_327_kanBeeindigen .voogdij ⟨false, false, false, b⟩ = b ∧ art1_266_327_kanBeeindigen .ouderlijkGezag ⟨false, false, false, b⟩ = false := by cases b <;> decide

/-- De rechterlijke maatregelen over gezag. -/
inductive Gezagsmaatregel where
  /-- 1:269 en 1:327 zoals die tot 2015 luidden. -/
  | ontzetting (g : Gezag)
  /-- 1:266 zoals dat tot 2015 luidde: ontheffing van een ongeschikte of onmachtige ouder. -/
  | ontheffing
  /-- 1:266 en 1:327, geldend recht. -/
  | beeindiging (g : Gezag)
  /-- 1:268 en 1:331: voorlopig; vervalt na drie maanden tenzij beëindiging is verzocht. -/
  | schorsing (g : Gezag)
  deriving DecidableEq, Repr

/-- Een maatregel over een persoon, met eventueel herstel in het gezag (1:277). -/
structure Gezagsbeslissing where
  maatregel : Gezagsmaatregel
  /-- De beslissing is van kracht. -/
  vanKracht : Bool := true
  /-- 1:277: de ouder is in het gezag hersteld. -/
  hersteld : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 3:7 lid 1 onder b, letterlijke lezing**: alleen een ontzetting van vóór 2015.
Of een ontzetting na herstel nog telt, zegt de APV niet; wij lezen "is ontzet" als een nog
bestaande toestand. -/
def ontzet_letterlijk (bs : List Gezagsbeslissing) : Bool :=
  bs.any fun b => b.vanKracht && !b.hersteld &&
    match b.maatregel with | .ontzetting _ => true | _ => false

/-- **Koppelpunt APV 3:7 lid 1 onder b, ruime lezing**: ook beëindiging naar geldend recht. -/
def ontzet_ruim (bs : List Gezagsbeslissing) : Bool :=
  bs.any fun b => b.vanKracht && !b.hersteld &&
    match b.maatregel with | .ontzetting _ | .beeindiging _ => true | _ => false

theorem ontzet_letterlijk_dan_ruim (bs : List Gezagsbeslissing)
    (h : ontzet_letterlijk bs = true) : ontzet_ruim bs = true := by
  simp only [ontzet_letterlijk, ontzet_ruim, List.any_eq_true] at *
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, ?_⟩
  cases hm : b.maatregel <;> simp_all

/-- Bij alleen maatregelen naar geldend recht is de letterlijke weigeringsgrond leeg. -/
theorem ontzet_letterlijk_leegNaarGeldendRecht (g : Gezag) :
    ontzet_letterlijk [⟨.beeindiging g, true, false⟩] = false ∧
    ontzet_ruim [⟨.beeindiging g, true, false⟩] = true := by cases g <;> decide

/-- **Ook in de ruime lezing telt een schorsing of een oude ontheffing niet als ontzetting**, en evenmin een beslissing die niet meer van kracht is of een ouder die in het gezag is hersteld. -/
theorem ontzet_ruim_grenzen (g : Gezag) (v h : Bool) : ontzet_ruim [⟨.schorsing g, v, h⟩] = false ∧ ontzet_ruim [⟨.ontheffing, v, h⟩] = false ∧ ontzet_ruim [⟨.beeindiging g, false, h⟩] = false ∧
    ontzet_ruim [⟨.beeindiging g, v, true⟩] = false := by cases v <;> cases h <;> simp [ontzet_ruim]

end Wetgeving.BurgerlijkWetboek
