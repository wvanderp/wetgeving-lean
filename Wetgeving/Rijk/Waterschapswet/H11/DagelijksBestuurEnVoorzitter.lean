import Wetgeving.Rijk.Gemeentewet.H10.Uitoefening
import Wetgeving.Rijk.Waterschapswet.H10.AlgemeenBestuur
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren

/-!
# Waterschapswet, hoofdstuk XI en XII: de bevoegdheid van het dagelijks bestuur en de voorzitter (art. 84–97)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Art. 87 en 90–93 zijn vervallen.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 84–86: dagelijks bestuur, opsporing en procederen -/

/-- Een taak uit art. 84. -/
@[artikel "84" 1, artikel "84" 2, artikel "84" 3]
inductive Bestuurstaak where
  | dagelijkseAangelegenheden | voorbereiden | uitvoeren
  deriving DecidableEq, Repr

/-- Art. 84: wie de taak heeft: het dagelijks bestuur; alleen het uitvoeren kan het reglement aan de voorzitter geven. -/
@[artikel "84" 1, artikel "84" 2, artikel "84" 3]
def Bestuurstaak.door (t : Bestuurstaak) (reglementBelastVoorzitter : Bool) : Orgaan := if t == .uitvoeren && reglementBelastVoorzitter then .voorzitter else .dagelijksBestuur

theorem bestuurstaak_door (t : Bestuurstaak) (r : Bool) : t.door r = .voorzitter ↔ t = .uitvoeren ∧ r = true := by cases t <;> cases r <;> decide

/-- Wat een ambtenaar van het waterschap wil opsporen (art. 85). -/
@[artikel "85" 1, artikel "85" 2]
inductive Feit where
  | keur
  /-- Lid 1, tweede zin: een provinciale verordening; `toezichtOpgedragen`: zij draagt het toezicht aan het dagelijks bestuur op. -/
  | provincialeVerordening (toezichtOpgedragen : Bool)
  /-- Lid 2: wederspannigheid of niet voldoen aan een bevel (art. 179–182 en 184 Sr); `eigenBevel`: over een bevel, vordering of handeling van hemzelf. -/
  | tegenGezag (eigenBevel : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 85: mag een bij besluit van het dagelijks bestuur aangewezen ambtenaar dit opsporen? -/
@[artikel "85" 1, artikel "85" 2]
def Feit.magAangewezene : Feit → Bool
  | .keur => true
  | .provincialeVerordening toezichtOpgedragen => toezichtOpgedragen
  | .tegenGezag eigenBevel => eigenBevel
  | .ander => false

/-- Art. 85 met art. 141 Sv: mag deze persoon het feit opsporen? "Onverminderd" de gewone opsporingsambtenaren. -/
@[artikel "85" 1, artikel "85" 2]
def magOpsporen (functie : WetboekVanStrafvordering.Art141_Functie) (aangewezenDoorDagelijksBestuur : Bool) (f : Feit) : Bool := WetboekVanStrafvordering.art141_opsporingsambtenaar functie || (aangewezenDoorDagelijksBestuur && f.magAangewezene)

/-- **Een handhaver van het waterschap mag alleen de keur en wat daarbij hoort opsporen; de officier van justitie alles.** Zonder aanwijzing mag een ambtenaar niets. -/
theorem opsporen_grenzen (a t : Bool) (f : Feit) : magOpsporen .geen true .keur = true ∧ magOpsporen .geen false f = false ∧ magOpsporen .geen a .ander = false ∧ magOpsporen .geen true (.tegenGezag t) = t ∧ magOpsporen .geen true (.provincialeVerordening t) = t ∧
    magOpsporen .officierVanJustitie a f = true := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> cases a <;> cases t <;> simp [magOpsporen, WetboekVanStrafvordering.art141_opsporingsambtenaar, Feit.magAangewezene]

/-- Een processtap van het dagelijks bestuur (art. 86). -/
@[artikel "86" 1, artikel "86" 2, artikel "86" 3]
inductive Processtap where
  /-- Lid 1: conservatoire maatregelen en het voorkomen van verjaring of verlies van recht of bezit. -/
  | bewaren
  /-- Lid 2: kort geding of voeging in een strafzaak (art. 51f Sv). -/
  | kortGedingOfVoeging
  /-- Lid 3: spoedshalve beroep, bezwaar of een voorlopige voorziening. -/
  | beroepOfBezwaar (spoed : Bool)
  /-- Een gewone procedure. -/
  | bodemprocedure
  deriving DecidableEq, Repr

/-- Art. 86 lid 1–3 met art. 77: mag het dagelijks bestuur dit zelf? Bij lid 2 niet als het algemeen bestuur al besliste; voor een gewone procedure is het algemeen bestuur nodig (`doorAlgemeenBestuur`). -/
@[artikel "86" 1, artikel "86" 2, artikel "86" 3]
def Processtap.magZelf (p : Processtap) (algemeenBestuurBesliste doorAlgemeenBestuur : Bool) : Bool :=
  match p with
  | .bewaren => true
  | .kortGedingOfVoeging => !algemeenBestuurBesliste || doorAlgemeenBestuur
  | .beroepOfBezwaar spoed => spoed || doorAlgemeenBestuur
  | .bodemprocedure => doorAlgemeenBestuur

/-- Art. 86 lid 4: moet het beroep of bezwaar worden ingetrokken? Als het algemeen bestuur het niet in zijn eerstvolgende vergadering of binnen drie maanden bekrachtigt, tenzij het reglement anders bepaalt. -/
@[artikel "86" 4]
def art86_lid4_intrekken (genomen : Dag) (eerstvolgendeVergadering : Dag) (bekrachtigd : Option Dag) (reglementAnders : Bool) : Bool :=
  !reglementAnders && !bekrachtigd.any fun d => decide (d ≤ eerstvolgendeVergadering) || decide (d ≤ Kalender.maandenLater genomen 3)

/-- **Het dagelijks bestuur kan snel beroep instellen, maar niet zonder het algemeen bestuur doorprocederen.** -/
theorem procederen (b d s : Bool) : Processtap.bewaren.magZelf b d = true ∧ Processtap.bodemprocedure.magZelf b d = d ∧ Processtap.kortGedingOfVoeging.magZelf b d = (!b || d) ∧ (Processtap.beroepOfBezwaar s).magZelf b d = (s || d) ∧
    (let g := Datum.nr ⟨2026, 3, 2⟩; art86_lid4_intrekken g (g + 30) none false = true ∧ art86_lid4_intrekken g (g + 30) none true = false ∧ art86_lid4_intrekken g (g + 30) (some (g + 92)) false = false ∧ art86_lid4_intrekken g (g + 30) (some (g + 93)) false = true ∧
      art86_lid4_intrekken g (g + 120) (some (g + 120)) false = false) := by cases b <;> cases d <;> cases s <;> decide +kernel

/-! ## Art. 88, 89 en 97: mandaat en verantwoording -/

/-- Art. 88: kan het dagelijks bestuur deze leden mandaat geven? Een of meer eigen leden. -/
@[artikel "88"]
def art88_magMandateren {P : Type} [DecidableEq P] (dagelijksBestuur gemandateerden : List P) : Bool := !gemandateerden.isEmpty && gemandateerden.all dagelijksBestuur.contains

/-- Art. 89 lid 1 en 97 lid 1: wie over welk bestuur verantwoording schuldig is aan het algemeen bestuur: over dat van het dagelijks bestuur elk lid, samen en afzonderlijk; over dat van de voorzitter alleen hij. -/
@[artikel "89" 1, artikel "97" 1]
def verantwoordingSchuldig {P : Type} [DecidableEq P] (dagelijksBestuur : List P) (voorzitter : P) (overBestuurVanVoorzitter : Bool) (p : P) : Bool := if overBestuurVanVoorzitter then p == voorzitter else dagelijksBestuur.contains p

/-- Ook wie een taak uitbesteedt aan één lid, blijft zelf verantwoordelijk; een buitenstaander kan geen mandaat op grond van art. 88 krijgen. -/
theorem mandaat_verantwoording : art88_magMandateren [0, 1, 2] [1] = true ∧ art88_magMandateren [0, 1, 2] [1, 9] = false ∧ art88_magMandateren [0, 1, 2] [] = false ∧ [0, 1, 2, 9].map (verantwoordingSchuldig [0, 1, 2] 0 false) = [true, true, true, false] ∧
    [0, 1, 2, 9].map (verantwoordingSchuldig [0, 1, 2] 0 true) = [true, false, false, false] := by decide

/-- Art. 89 lid 2 en 97 lid 2: moeten de inlichtingen worden gegeven? Alleen op vragen van leden, en niet bij strijd met het openbaar belang. Een plicht om uit zichzelf te informeren staat er niet. -/
@[artikel "89" 2, artikel "97" 2]
def moetVerstrekken (strijdMetOpenbaarBelang : Bool) (v : Gemeentewet.Inlichtingenvraag) : Bool := v == .doorLeden && !strijdMetOpenbaarBelang

/-- **Een dagelijks bestuur hoeft het algemeen bestuur niet uit zichzelf in te lichten, een college de raad wel** (art. 169 lid 2 Gemeentewet). Wie niets vraagt, hoeft niets te horen. -/
theorem inlichten_alleenOpVraag (s : Bool) : moetVerstrekken s .nodigVoorTaakRaad = false ∧ Gemeentewet.Inlichtingenvraag.nodigVoorTaakRaad.moetVerstrekken s = true ∧ moetVerstrekken s .doorLeden = Gemeentewet.Inlichtingenvraag.doorLeden.moetVerstrekken s := by cases s <;> decide

/-! ## Art. 94–96: de voorzitter -/

/-- Een taak van de voorzitter (art. 94 lid 1 en 2). -/
@[artikel "94" 1, artikel "94" 2]
inductive Bevordertaak where
  | goedeBehartiging | bestuurlijkeIntegriteit
  deriving DecidableEq, Repr

/-- Art. 94 lid 1 en 2: bevordert de voorzitter dit? -/
@[artikel "94" 1, artikel "94" 2]
def Bevordertaak.vanVoorzitter : Bevordertaak → Bool
  | .goedeBehartiging | .bestuurlijkeIntegriteit => true

/-- Art. 94 lid 3 met 45: mag de voorzitter meestemmen? In het algemeen bestuur heeft hij alleen "een raadgevende stem"; in het dagelijks bestuur, waarvan hij lid is (art. 40), stemt hij gewoon. -/
@[artikel "94" 3, artikel "40" 1]
def voorzitterStemt : Orgaan → Bool
  | .dagelijksBestuur => true
  | .algemeenBestuur | .voorzitter => false

/-- Art. 55 en 94 lid 4: is een stuk van dit bestuur goed ondertekend? Door de voorzitter, en mede door de secretaris. -/
@[artikel "94" 4, artikel "55"]
def stukOndertekend (o : Orgaan) (doorVoorzitter doorSecretaris : Bool) : Bool := doorVoorzitter && (doorSecretaris || !art55_aanwezigEnTekentMede o)

/-- **De voorzitter leidt het algemeen bestuur zonder stem**, en zonder zijn handtekening én die van de secretaris gaat er niets uit. -/
theorem voorzitter_stem (b : Bevordertaak) (v s : Bool) : voorzitterStemt .algemeenBestuur = false ∧ voorzitterStemt .dagelijksBestuur = true ∧ stukOndertekend .algemeenBestuur v s = (v && s) ∧ stukOndertekend .dagelijksBestuur v s = (v && s) ∧ stukOndertekend .voorzitter v s = v ∧
    b.vanVoorzitter = true := by cases b <;> cases v <;> cases s <;> decide

/-- Art. 95: wie het waterschap rechtsgeldig vertegenwoordigt: de voorzitter, of wie hij machtigt met instemming van het dagelijks bestuur. -/
@[artikel "95"]
def art95_vertegenwoordigt {P : Type} [DecidableEq P] (voorzitter : P) (gemachtigde : Option P) (dagelijksBestuurStemtIn : Bool) (p : P) : Bool := p == voorzitter || (gemachtigde == some p && dagelijksBestuurStemtIn)

/-- Een burgemeester kan zelf een ander aanwijzen, een voorzitter van een waterschap heeft daar zijn dagelijks bestuur voor nodig. -/
theorem art95_instemming (i : Bool) : art95_vertegenwoordigt 1 (some 2) i 2 = i ∧ art95_vertegenwoordigt 1 none i 2 = false ∧ art95_vertegenwoordigt 1 (some 2) i 1 = true := by cases i <;> decide

/-- Een noodsituatie (art. 96). -/
@[artikel "96" 1]
structure Noodsituatie where
  /-- Het bestuur dat bevoegd is, kan niet vooraf bijeen worden geroepen. -/
  geenTijdVoorBijeenroepen : Bool
  /-- De veiligheid of goede staat van een waterstaatswerk is in gevaar. -/
  waterstaatswerkInGevaar : Bool
  /-- Het gevaar is onmiddellijk en ernstig, of dreigt dat te worden. -/
  onmiddellijkEnErnstig : Bool
  /-- De toestand duurt nog voort. -/
  duurtVoort : Bool
  /-- Het bevoegde bestuur gebruikte zijn bevoegdheid nog niet. -/
  bestuurHandeldeNogNiet : Bool
  deriving DecidableEq, Repr

/-- Art. 96 lid 1: mag de voorzitter alle maatregelen nemen waartoe de besturen bevoegd zijn? -/
@[artikel "96" 1]
def Noodsituatie.magIngrijpen (n : Noodsituatie) : Bool := n.geenTijdVoorBijeenroepen && n.waterstaatswerkInGevaar && n.onmiddellijkEnErnstig && n.duurtVoort && n.bestuurHandeldeNogNiet

/-- Art. 96 lid 2: aan wie de voorzitter het onverwijld meldt: het bestuur dat bevoegd was, en gedeputeerde staten. -/
@[artikel "96" 2]
def art96_meldtAan (bevoegd : Orgaan) : List Voorziener := [.orgaan bevoegd, .gedeputeerdeStaten]

/-- **Bij hoogwater mag de voorzitter doen wat het hele bestuur mag, maar niet meer dan dat**, en alleen tot het bestuur zelf handelt. Dan legt hij ook zelf de last onder bestuursdwang op. -/
theorem noodsituatie_elkeEis (a b c d e : Bool) (o : Orgaan) : ((Noodsituatie.mk a b c d e).magIngrijpen = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true) ∧ .gedeputeerdeStaten ∈ art96_meldtAan o ∧ .orgaan o ∈ art96_meldtAan o ∧
    bestuursdwangDoor false (Noodsituatie.mk true true true true true).magIngrijpen = .orgaan .voorzitter := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [Noodsituatie.magIngrijpen, art96_meldtAan, bestuursdwangDoor]

end Wetgeving.Waterschapswet
