import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Adoptie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen

/-!
# Burgerlijk Wetboek Boek 1, titel 14: ouderlijk gezag (art. 1:245–1:253y)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Gezin.gezag` rekent uit wie van rechtswege het gezag heeft. De toetsen waarmee de rechter een verzoek om gezag beoordeelt, verschillen per artikel;
`Gezagsverzoek.toets` zet ze naast elkaar.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Algemeen (art. 1:245–1:250) -/

/-- Art. 1:245 lid 1: "Minderjarigen staan onder gezag." Moet er op deze dag iemand met het gezag zijn belast? -/
@[artikel "1:245" 1]
def art1_245_gezagVereist (geboren op : Datum) (meerderjarigVerklaard : Bool := false) : Bool := art1_233_minderjarig geboren op meerderjarigVerklaard

/-- **Een kind van zeventien zonder gezagsdrager is altijd een zaak voor de raad; vanaf achttien niet meer.** Staat hij "niet onder het wettelijk vereiste gezag", dan verzoekt de raad de rechter daarin te voorzien (art. 1:241 lid 1). -/
theorem art1_245_lid1_raad (uitgeoefend : Bool) : art1_245_gezagVereist ⟨2006, 2, 10⟩ ⟨2024, 2, 9⟩ = true ∧ art1_245_gezagVereist ⟨2006, 2, 9⟩ ⟨2024, 2, 9⟩ = false ∧
    art1_241_raadMoetVerzoeken false uitgeoefend = true := by refine ⟨by decide +kernel, by decide +kernel, rfl⟩

/-- Art. 1:245 lid 4: waarop het gezag betrekking heeft: de persoon, het bewind over het vermogen en de vertegenwoordiging in burgerlijke handelingen. Welk deel een ander kan krijgen: `Bewindsafwijking.raakt`. -/
@[artikel "1:245" 4]
inductive Gezagsonderdeel where
  | persoon
  | bewindOverVermogen
  /-- "Zowel in als buiten rechte". -/
  | vertegenwoordiging
  deriving DecidableEq, Repr

/-- Art. 1:246: onbevoegd is wie minderjarig is, onder curatele staat of door een blijvende stoornis het gezag niet kan uitoefenen. -/
@[artikel "1:246"]
def art1_246_onbevoegd (geboren op : Datum) (curatelen : List Curatele := []) (stoornis tijdelijk meerderjarigVerklaard : Bool := false) : Bool :=
  art1_233_minderjarig geboren op meerderjarigVerklaard || staatOnderCuratele curatelen op.nr || (stoornis && !tijdelijk)

/-- **Curatele wegens drank- of drugsmisbruik kost net zo goed het gezag als curatele wegens een lichamelijke of geestelijke toestand.** Art. 1:246 maakt geen onderscheid naar de grond; art. 1:204 lid 5 wel: wie wegens misbruik onder
curatele staat, erkent zonder toestemming van de kantonrechter. -/
theorem art1_246_curatele (geboren op : Datum) (c : Curatele) (grond : Art1_378_Grond) (h : staatOnderCuratele [c] op.nr = true) :
    art1_246_onbevoegd geboren op [c] = true ∧ ({ wegensToestand := grond == .toestand } : Erkenningscuratele).mag = (grond == .drankOfDrugs) := by
  refine ⟨by simp [art1_246_onbevoegd, h], ?_⟩
  cases grond <;> decide

/-- Wie een kind verzorgt en opvoedt. -/
@[artikel "1:247" 1, artikel "1:248", artikel "1:253v" 1]
inductive Verzorger where
  | ouderMetGezag
  /-- De ander die samen met een ouder het gezag heeft (art. 1:253t of 1:253sa). -/
  | anderMetGezag
  | voogd
  /-- Zonder dat hem het gezag toekomt, zoals een pleegouder of een ouder zonder gezag. -/
  | zonderGezag
  deriving DecidableEq, Repr

/-- Wat art. 1:247 van een verzorger vraagt. -/
@[artikel "1:247" 1, artikel "1:247" 2, artikel "1:247" 3]
inductive Opvoedingsplicht where
  /-- Lid 1: "de plicht en het recht" het kind te verzorgen en op te voeden. -/
  | verzorgenEnOpvoeden
  /-- Lid 2: zorg en verantwoordelijkheid voor het "geestelijk en lichamelijk welzijn en de veiligheid". -/
  | welzijnEnVeiligheid
  /-- Lid 2: "het bevorderen van de ontwikkeling van zijn persoonlijkheid". -/
  | persoonlijkheid
  /-- Lid 2, tweede zin (`art1_247_geoorloofd`). -/
  | geenGeweld
  /-- Lid 3: "de ontwikkeling van de banden van zijn kind met de andere ouder te bevorderen". -/
  | bandMetAndereOuder
  deriving DecidableEq, Repr

/-- Art. 1:247 lid 1 tot en met 3 en 1:248: op wie rust deze plicht krachtens deze artikelen? Lid 1 en 3 horen bij het ouderlijk gezag, en gelden overeenkomstig voor de ander die dat gezag
met een ouder deelt (art. 1:253v lid 1 en 1:253sa lid 2). Voor de voogd en wie zonder gezag verzorgt, geldt alleen lid 2 overeenkomstig; wat een voogd
verder moet, staat in art. 1:336. -/
@[artikel "1:247" 1, artikel "1:247" 2, artikel "1:247" 3, artikel "1:248", artikel "1:253v" 1]
def Opvoedingsplicht.rustOp (p : Opvoedingsplicht) (v : Verzorger) : Bool := match p with
  | .welzijnEnVeiligheid | .persoonlijkheid | .geenGeweld => true
  | .verzorgenEnOpvoeden | .bandMetAndereOuder => v == .ouderMetGezag || v == .anderMetGezag

/-- **Een pleegouder mag net zomin slaan als een ouder, maar hoeft volgens deze titel de band met de ouders niet te bevorderen.** Art. 1:248 noemt alleen lid 2. -/
theorem art1_248_alleenLid2 (v : Verzorger) : Opvoedingsplicht.geenGeweld.rustOp v = true ∧ Opvoedingsplicht.welzijnEnVeiligheid.rustOp v = true ∧ Opvoedingsplicht.persoonlijkheid.rustOp v = true ∧
    Opvoedingsplicht.bandMetAndereOuder.rustOp .ouderMetGezag = true ∧ (v = .voogd ∨ v = .zonderGezag → Opvoedingsplicht.bandMetAndereOuder.rustOp v = false ∧ Opvoedingsplicht.verzorgenEnOpvoeden.rustOp v = false) := by
  cases v <;> decide

/-- **De partner die met de moeder het gezag deelt, heeft dezelfde plichten als zij**, ook die om de band van het kind met de andere ouder te bevorderen. -/
@[artikel "1:253v" 1]
theorem art1_253v_lid1_opvoeding (p : Opvoedingsplicht) : p.rustOp .anderMetGezag = true ∧ p.rustOp .ouderMetGezag = true := by cases p <;> decide

/-- Art. 1:247 lid 2, tweede zin, en 1:248: "geen geestelijk of lichamelijk geweld of enige andere vernederende behandeling", voor ouder, voogd en iedere andere verzorger. -/
@[artikel "1:247" 2, artikel "1:248"]
def art1_247_geoorloofd (geestelijkGeweld lichamelijkGeweld vernederend : Bool) : Bool := !(geestelijkGeweld || lichamelijkGeweld || vernederend)

/-- **Een tik mag niet, en vernederen zonder aan te raken ook niet.** -/
theorem art1_247_lid2_geenTik (g l v : Bool) : art1_247_geoorloofd g l v = true ↔ g = false ∧ l = false ∧ v = false := by cases g <;> cases l <;> cases v <;> decide

/-- Hoe het samenleven van de ouders eindigt. -/
@[artikel "1:247" 4]
inductive Ouderseinde where
  | dood
  /-- Ontbinding van het huwelijk of het geregistreerd partnerschap, anders dan door de dood. -/
  | scheiding
  | tafelEnBed
  /-- Het beëindigen van de samenleving; `erkenningOfAantekening`: de ouders oefenen het gezag samen uit "op grond van artikel 251b, eerste lid, of een aantekening als bedoeld in artikel 252, eerste lid", en niet bijvoorbeeld door een
  beslissing van de rechter (art. 1:253c). -/
  | samenleving (erkenningOfAantekening : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:247 lid 4: een kind over wie de ouders gezamenlijk het gezag uitoefenen, "behoudt" na hun uiteengaan recht op een gelijkwaardige verzorging en opvoeding door beide ouders. -/
@[artikel "1:247" 4]
def art1_247_gelijkwaardig (gezamenlijkGezag : Bool) (e : Ouderseinde) : Bool := gezamenlijkGezag && match e with
  | .dood => false
  | .scheiding | .tafelEnBed => true
  | .samenleving erkenningOfAantekening => erkenningOfAantekening

/-- Art. 1:247 lid 5: hoeveel de ouders van gelijkwaardigheid afwijken, bijvoorbeeld in dagen per maand. In een overeenkomst of ouderschapsplan "kunnen" zij rekening houden met praktische belemmeringen die door het uiteengaan ontstaan, maar
"uitsluitend voor zover en zolang" die er zijn. `afspraak`: de afgesproken afwijking; `belemmeringNu`: hoe ver de belemmering nu reikt. -/
@[artikel "1:247" 5]
def art1_247_lid5_afwijking (afspraak belemmeringNu : Nat) : Nat := min afspraak belemmeringNu

/-- **Praktische bezwaren nemen het recht op gelijkwaardige verzorging niet weg; zij geven alleen ruimte voor een afgesproken afwijking, zolang en zover zij reiken.** Zonder afspraak of zonder belemmering is er geen afwijking. -/
theorem art1_247_afspraakNodig (a b : Nat) : art1_247_lid5_afwijking 0 b = 0 ∧ art1_247_lid5_afwijking a 0 = 0 ∧ art1_247_lid5_afwijking a b ≤ b ∧ art1_247_lid5_afwijking a b ≤ a :=
  ⟨Nat.zero_min _, Nat.min_zero _, Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-- Art. 1:247a: ongehuwde ouders met gezamenlijk gezag door erkenning of aantekening die hun samenleving beëindigen, maken een ouderschapsplan. Bij scheiding volgt die plicht uit art. 815 van het Wetboek van Burgerlijke Rechtsvordering zelf. -/
@[artikel "1:247a"]
def art1_247a_plan (gezamenlijkGezag : Bool) (e : Ouderseinde) : Bool := gezamenlijkGezag && e == .samenleving true

/-- **Kregen ongehuwde ouders het gezamenlijk gezag van de rechter, dan geven lid 4 en art. 1:247a hun geen plicht tot een ouderschapsplan en het kind geen recht op gelijkwaardige verzorging**: die noemen alleen erkenning en aantekening. -/
theorem art1_247a_doorRechter : art1_247a_plan true (.samenleving true) = true ∧ art1_247_gelijkwaardig true (.samenleving true) = true ∧
    art1_247a_plan true (.samenleving false) = false ∧ art1_247_gelijkwaardig true (.samenleving false) = false ∧
    art1_247a_plan true .scheiding = false ∧ art1_247_gelijkwaardig true .scheiding = true ∧ art1_247_gelijkwaardig true .dood = false := by decide

vereist WetboekVanBurgerlijkeRechtsvordering art "815" voor art1_247a_plan omdat "art. 1:247a: de inhoud van het ouderschapsplan"

/-- Art. 1:249: de minderjarige houdt rekening met de bevoegdheden van wie het gezag heeft en met de belangen van zijn huisgenoten. Een sanctie noemt de wet niet. -/
@[artikel "1:249"]
inductive Rekeninghouden where
  | bevoegdhedenVanGezag
  | belangenVanHuisgenoten
  deriving DecidableEq, Repr

/-- Art. 1:249: moet de minderjarige hier rekening mee houden? Met de bevoegdheden die de ouder of voogd "in het kader van de uitoefening van het gezag" toekomen, en met de belangen van "de overige leden van het gezin waarvan hij deel
uitmaakt". -/
@[artikel "1:249"]
def Rekeninghouden.moet (r : Rekeninghouden) (binnenGezag lidVanHetGezin : Bool) : Bool := match r with
  | .bevoegdhedenVanGezag => binnenGezag
  | .belangenVanHuisgenoten => lidVanHetGezin

/-- **Wie op kamers woont, hoeft geen rekening meer te houden met het gezin, maar tot zijn achttiende wel met wie het gezag heeft.** Wat buiten het gezag valt, bindt hem niet. -/
theorem art1_249_opKamers (g : Bool) : Rekeninghouden.bevoegdhedenVanGezag.moet true false = true ∧ Rekeninghouden.belangenVanHuisgenoten.moet g false = false ∧
    Rekeninghouden.bevoegdhedenVanGezag.moet false true = false := by cases g <;> decide

/-- Wie een bijzondere curator benoemt. -/
@[artikel "1:250" 1, artikel "1:250" 2]
inductive CuratorBenoemer where
  | rechtbank
  | kantonrechter
  | rechterVanDeZaak
  | kinderrechter
  deriving DecidableEq, Repr

/-- Art. 1:250: een bijzondere curator bij belangenstrijd met ouder of voogd, als de rechter dat nodig vindt. Hij vertegenwoordigt de minderjarige "ter zake", in en buiten rechte. Een belanghebbende kan erom vragen, maar de rechter kan het
ook ambtshalve; wie vraagt, maakt dus niet uit. Lid 2: altijd bij een verzoek naar art. 1:242a (de ene ouder verdacht van doding van de andere). -/
@[artikel "1:250" 1, artikel "1:250" 2]
def art1_250_benoemer (verzoek242a belangenstrijd noodzakelijk zaakAanhangig overVermogen : Bool) : Option CuratorBenoemer :=
  if verzoek242a then some .kinderrechter
  else if !(belangenstrijd && noodzakelijk) then none
  else if zaakAanhangig then some .rechterVanDeZaak else if overVermogen then some .kantonrechter else some .rechtbank

/-! ## Gezag van rechtswege (art. 1:251–1:253b, 1:253aa, 1:253q en 1:253sa) -/

/-- Wie gezag kan hebben. -/
@[artikel "1:245" 3, artikel "1:245" 5]
inductive Gezagsdrager where
  /-- De moeder uit wie het kind is geboren. -/
  | moeder
  | andereOuder
  /-- De echtgenoot of partner van de moeder die geen ouder is (art. 1:253sa), of een ander die met een ouder het gezag heeft (art. 1:253t). -/
  | partnerNietOuder
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:245 lid 2, 3 en 5: is het gezag van deze persoon ouderlijk gezag of voogdij? Wat een ouder krachtens art. 1:253sa of 1:253t "samen met een ander dan een ouder uitoefent, wordt aangemerkt als ouderlijk gezag dat door ouders
gezamenlijk wordt uitgeoefend, tenzij uit een wettelijke bepaling het tegendeel voortvloeit" (`tegendeel`). -/
@[artikel "1:245" 2, artikel "1:245" 3, artikel "1:245" 5]
def Gezagsdrager.soortGezag (d : Gezagsdrager) (samenMetOuder tegendeel : Bool) : Gezag := match d with
  | .moeder | .andereOuder => art1_245_lid3_gezag true
  | .partnerNietOuder => art1_245_lid3_gezag (samenMetOuder && !tegendeel)
  | .voogd => art1_245_lid3_gezag false

/-- **De echtgenote van de moeder heeft ouderlijk gezag, geen voogdij, zolang zij het samen met de moeder uitoefent.** Sterft de moeder, dan wordt het voogdij (art. 1:253x lid 1). -/
theorem art1_245_lid5_partner (s t : Bool) : Gezagsdrager.partnerNietOuder.soortGezag true false = .ouderlijkGezag ∧ Gezagsdrager.partnerNietOuder.soortGezag false t = .voogdij ∧
    Gezagsdrager.moeder.soortGezag s t = .ouderlijkGezag ∧ Gezagsdrager.voogd.soortGezag s t = .voogdij := by cases s <;> cases t <;> decide

/-- Hoe het verloopt met de voogdij over een kind waarvan de moeder sinds haar bevalling onbevoegd is. -/
@[artikel "1:253b" 2]
inductive Voogdijverloop where
  /-- Er was nooit een voogd. -/
  | geen
  /-- Een voogd is nu met de voogdij belast, voor of na de erkenning benoemd. -/
  | loopt
  /-- De voogd viel weg toen de moeder nog onbevoegd was: op het tijdstip waarop zij bevoegd wordt, is niemand belast. -/
  | geeindigdVoorBevoegdheid
  /-- De voogd viel pas weg toen de moeder al bevoegd was: op dat tijdstip was "een ander met het gezag belast". -/
  | geeindigdNaBevoegdheid
  deriving DecidableEq, Repr

/-- Wie het gezag had toen het kind werd erkend (bij een ongeboren kind: bij de geboorte), en als de moeder het niet had: waarom niet. -/
@[artikel "1:251b" 1, artikel "1:253b" 2]
inductive Erkenningsgezag where
  /-- De moeder, alleen. Wordt zij later onbevoegd, dan is dat `Gezin.moederOnbevoegd`. -/
  | moederAlleen
  /-- Lid 1 onder c. -/
  | moederMetAnder
  /-- Lid 1 onder a of b: de moeder was bij haar bevalling onbevoegd en was dat bij de erkenning nog. -/
  | moederSindsBevallingOnbevoegd (voogdij : Voogdijverloop)
  /-- Lid 1 onder a of b om een andere reden: de moeder raakte het gezag kwijt (curatele, beëindiging), kon het niet uitoefenen (art. 1:253r) of was overleden, of een ander was belast toen zij bevoegd werd. `voogd`: er is nu een voogd. -/
  | andereReden (voogd : Bool)
  deriving DecidableEq, Repr

/-- De akte van erkenning, voor zover van belang voor het gezag. -/
@[artikel "1:251b" 1, artikel "1:251b" 2]
structure Erkenningsakte where
  /-- Lid 2 onder a: beiden verklaren dat de moeder alleen het gezag heeft. -/
  verklaringMoederAlleen : Bool := false
  /-- Lid 2 onder b: vervangende toestemming van de rechtbank (art. 1:204 lid 3 en 4). -/
  vervangendeToestemming : Bool := false
  /-- Lid 1 onder a, b en c. -/
  gezag : Erkenningsgezag
  /-- Lid 1 onder d. -/
  erkennerHadEerderGezag : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:251b: erkenning geeft gezamenlijk gezag, tenzij een van de zes uitzonderingen geldt. -/
@[artikel "1:251b" 1, artikel "1:251b" 2]
def Erkenningsakte.gezamenlijk (e : Erkenningsakte) : Bool :=
  e.gezag == .moederAlleen && !(e.erkennerHadEerderGezag || e.verklaringMoederAlleen || e.vervangendeToestemming)

/-- Art. 1:251b: wie na de erkenning het gezag heeft als de moeder bevoegd is. Is er een voogd of deelt de moeder het met een ander, dan verandert de erkenning daar niets aan (lid 1 onder a en c). Had de moeder het, dan krijgt de erkenner het erbij, of houdt
zij het alleen (lid 1 onder d, met art. 1:253b lid 1, en lid 2). Ontbrak het gezag (onder b), dan krijgt de erkenner het niet, en de moeder het alleen van rechtswege als zij sinds de bevalling onbevoegd was en niemand belast is op het tijdstip waarop zij
bevoegd wordt (art. 1:253b lid 2). Anders moet de rechter voorzien. Een beslissing van de rechter gaat voor: `Gezin.inAfwijking`. -/
@[artikel "1:251b" 1, artikel "1:251b" 2, artikel "1:253b" 2]
def Erkenningsakte.dragers (e : Erkenningsakte) : List Gezagsdrager := match e.gezag with
  | .moederAlleen => if e.gezamenlijk then [.moeder, .andereOuder] else [.moeder]
  | .moederMetAnder => [.moeder, .partnerNietOuder]
  | .moederSindsBevallingOnbevoegd .geen | .moederSindsBevallingOnbevoegd .geeindigdVoorBevoegdheid => [.moeder]
  | .moederSindsBevallingOnbevoegd .loopt | .andereReden true => [.voogd]
  | .moederSindsBevallingOnbevoegd .geeindigdNaBevoegdheid | .andereReden false => []

/-- **Erkenning haalt het gezag niet weg bij wie het al heeft.** Een voogd blijft voogd, en de partner die het gezag met de moeder deelt houdt het. Wie erkent, krijgt het alleen als de moeder het bij de erkenning had. -/
theorem art1_251b_lid1_blijft : ({ gezag := .andereReden true } : Erkenningsakte).dragers = [.voogd] ∧ ({ gezag := .moederMetAnder } : Erkenningsakte).dragers = [.moeder, .partnerNietOuder] ∧
    ({ gezag := .moederAlleen, erkennerHadEerderGezag := true } : Erkenningsakte).dragers = [.moeder] ∧ ({ gezag := .moederAlleen, verklaringMoederAlleen := true } : Erkenningsakte).dragers = [.moeder] ∧
    ({ gezag := .moederAlleen } : Erkenningsakte).dragers = [.moeder, .andereOuder] ∧ (∀ e : Erkenningsakte, e.gezag ≠ .moederAlleen → .andereOuder ∉ e.dragers) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun e h => ?_⟩
  obtain ⟨v, t, g, d⟩ := e
  rcases g with _ | _ | (_ | _ | _ | _) | (_ | _) <;> simp_all [Erkenningsakte.dragers]

/-- Wanneer de ambtenaar van de burgerlijke stand de griffier inlicht. -/
@[artikel "1:251b" 2]
inductive Erkenningsmelding where
  | onverwijldNaErkenning
  /-- Bij erkenning van een ongeboren kind. -/
  | onverwijldNaGeboorteaangifte
  deriving DecidableEq, Repr

/-- Art. 1:251b lid 2, slotzin: van de verklaring dat de moeder het gezag alleen heeft, en van een erkenning met vervangende toestemming, doet de ambtenaar mededeling aan de griffier, ter aantekening in het gezagsregister. -/
@[artikel "1:251b" 2, artikel "1:244"]
def Erkenningsakte.melding (e : Erkenningsakte) (voorGeboorte : Bool) : Option (Gezagsaantekening × Erkenningsmelding) :=
  if e.verklaringMoederAlleen || e.vervangendeToestemming then some (.moederAlleen, if voorGeboorte then .onverwijldNaGeboorteaangifte else .onverwijldNaErkenning) else none

/-- **Een gewone erkenning staat niet in het gezagsregister, ook al geeft zij gezamenlijk gezag; alleen de uitzondering wordt aangetekend.** -/
theorem art1_251b_lid2_melding (v : Bool) : ({ gezag := .moederAlleen } : Erkenningsakte).melding v = none ∧ ({ gezag := .moederAlleen, vervangendeToestemming := true } : Erkenningsakte).melding false = some (.moederAlleen, .onverwijldNaErkenning) ∧
    ({ gezag := .moederAlleen, verklaringMoederAlleen := true } : Erkenningsakte).melding true = some (.moederAlleen, .onverwijldNaGeboorteaangifte) ∧ ({ gezag := .andereReden true } : Erkenningsakte).melding v = none := by cases v <;> decide

/-- De band tussen de ouders. -/
@[artikel "1:251" 1, artikel "1:251" 2, artikel "1:253aa" 1, artikel "1:253aa" 2, artikel "1:253b" 1]
inductive Ouderrelatie where
  /-- Alleen het moederschap van de geboortemoeder staat vast; `partner`: het kind is tijdens haar huwelijk of partnerschap geboren met iemand die geen ouder is. -/
  | eenOuder (partner : Bool)
  /-- Gehuwd of geregistreerde partners. -/
  | gehuwdOfPartners
  /-- Gehuwd of partners geweest; `haddenSamenGezag`: zij oefenden bij de ontbinding of de scheiding van tafel en bed het gezag gezamenlijk uit, en dan blijft dat zo. Bij een kind waarvan de band met de andere ouder pas later ontstond,
  was dat er niet. -/
  | gescheiden (haddenSamenGezag : Bool)
  /-- Nooit gehuwd: `erkend` bij erkenning, `aantekening` als in het gezagsregister gezamenlijk gezag is aangetekend (art. 1:252). -/
  | ongehuwd (erkend : Option Erkenningsakte) (aantekening : Bool)
  deriving DecidableEq, Repr

/-- Een gezin, met wie er onbevoegd is tot het gezag (art. 1:246). -/
structure Gezin where
  relatie : Ouderrelatie
  /-- De moeder is nu onbevoegd. Was zij dat al bij de bevalling, dan krijgt zij het gezag van rechtswege zodra zij bevoegd is (art. 1:253b lid 2), na een erkenning zoals `Erkenningsakte.gezag` zegt. -/
  moederOnbevoegd : Bool := false
  anderOnbevoegd : Bool := false
  /-- Wie het gezag heeft in afwijking van wat uit de relatie volgt: door een beslissing van de rechter (zoals na art. 1:251a of 1:253c, of een benoemde voogd), of doordat het bij hertrouwen niet herleefde (art. 1:253 lid 1). -/
  inAfwijking : Option (List Gezagsdrager) := none
  /-- Wie het gezag verloor door onbevoegdheid (art. 1:253q) of onmogelijkheid (art. 1:253r) en door de rechter nog niet "wederom met het gezag" is belast, ook als de grond is vervallen: de ouder die het alleen had (art. 1:253q lid 5), en allebei als zij het samen
  hadden en beiden uitvielen ("in de overige gevallen", art. 1:253r lid 2; bij onbevoegdheid een gekozen lezing, `herstelNaUitval`). Viel een van twee uit, dan herleeft het gezamenlijk gezag van rechtswege en hoort dat hier niet. Trouwen de ouders voor het eerst nadat de moeder het
  alleen had en door onbevoegdheid verloor, dan hoort zij hier niet meer: art. 1:251 lid 1 geeft beiden het gezag (gekozen lezing; andere lezing: zij heeft het pas als de rechter dat beslist). -/
  gezagVerloren : List Gezagsdrager := []
  deriving DecidableEq, Repr

/-- Wie het gezag van rechtswege zou hebben als iedereen bevoegd was. Art. 1:253b lid 1: zijn de ouders nooit gehuwd geweest of gehuwd geweest, en oefenen zij het gezag niet gezamenlijk uit, dan heeft de moeder het alleen. -/
@[artikel "1:251" 1, artikel "1:251" 2, artikel "1:251b" 1, artikel "1:252" 1, artikel "1:253aa" 1, artikel "1:253aa" 2, artikel "1:253b" 1, artikel "1:253sa" 1, artikel "1:253sa" 2]
def Ouderrelatie.dragers : Ouderrelatie → List Gezagsdrager
  | .eenOuder partner => if partner then [.moeder, .partnerNietOuder] else [.moeder]
  | .gehuwdOfPartners => [.moeder, .andereOuder]
  | .gescheiden samen => if samen then [.moeder, .andereOuder] else [.moeder]
  | .ongehuwd erkend aantekening => if aantekening then [.moeder, .andereOuder] else (erkend.map (·.dragers)).getD [.moeder]

/-- Het gezag. Art. 1:253q lid 1: is een van twee onbevoegd, dan heeft de ander het alleen. Art. 1:253b lid 1 en 2: een bij de bevalling onbevoegde alleenstaande moeder krijgt het zodra zij bevoegd wordt, "tenzij op dat tijdstip een ander met het
gezag is belast" (`inAfwijking`). Art. 1:253q lid 5 en 1:253r lid 2: wie het verloor zonder dat een ander alleen doorging, heeft het pas weer als de rechter dat beslist (`gezagVerloren`). Een lege lijst betekent dat de
rechter moet voorzien. -/
@[artikel "1:253b" 1, artikel "1:253b" 2, artikel "1:253q" 1, artikel "1:253q" 5, artikel "1:253r" 2]
def Gezin.gezag (g : Gezin) : List Gezagsdrager :=
  (g.inAfwijking.getD g.relatie.dragers).filter fun d => match d with
    | .moeder => !g.moederOnbevoegd && !g.gezagVerloren.contains .moeder
    | .andereOuder => !g.anderOnbevoegd && !g.gezagVerloren.contains .andereOuder
    | .partnerNietOuder => !g.anderOnbevoegd && !g.gezagVerloren.contains .partnerNietOuder
    | .voogd => true

/-- **Wordt een meisje van zestien moeder en komt er een voogd, dan houdt die het gezag ook als zij achttien wordt.** Zij moet de rechter erom vragen (art. 1:253b lid 3). Was er niemand met het gezag belast, dan krijgt zij het op haar verjaardag
vanzelf. -/
theorem art1_253b_lid2_voogdBlijft (o : Bool) :
    ({ relatie := .eenOuder false, moederOnbevoegd := o, inAfwijking := some [.voogd] } : Gezin).gezag = [.voogd] ∧
      ({ relatie := .eenOuder false, moederOnbevoegd := true } : Gezin).gezag = [] ∧ ({ relatie := .eenOuder false } : Gezin).gezag = [.moeder] := by cases o <;> decide

/-- **Erkent haar vriend het kind van een meisje van zestien, dan krijgt hij het gezag niet, en heeft zij het alleen zodra zij achttien wordt, tenzij er dan een voogd is.** Het maakt niet uit of die voogd voor of na de erkenning kwam. Overlijdt hij voordat
zij achttien is, dan is er niemand belast en krijgt zij het alsnog; overlijdt hij daarna, dan moet zij de rechter erom vragen. -/
theorem art1_253b_lid2_naErkenning (a o : Bool) :
    let g (v : Voogdijverloop) (onbevoegd : Bool) : Gezin := { relatie := .ongehuwd (some { gezag := .moederSindsBevallingOnbevoegd v }) false, moederOnbevoegd := onbevoegd, anderOnbevoegd := a }
    (g .geen true).gezag = [] ∧ (g .geen false).gezag = [.moeder] ∧ (g .loopt o).gezag = [.voogd] ∧ (g .geeindigdVoorBevoegdheid true).gezag = [] ∧ (g .geeindigdVoorBevoegdheid false).gezag = [.moeder] ∧
      (g .geeindigdNaBevoegdheid o).gezag = [] ∧ ({ g .geen o with inAfwijking := some [.voogd] } : Gezin).gezag = [.voogd] := by cases a <;> cases o <;> decide

/-- **Ontbrak het gezag doordat de moeder onder curatele kwam of in coma raakte, dan krijgt niemand het vanzelf**, ook zij niet als dat voorbij is: de rechter moet voorzien (art. 1:253q lid 5 en 1:253r). -/
theorem art1_251b_lid1_andereReden (a o : Bool) :
    ({ relatie := .ongehuwd (some { gezag := .andereReden false }) false, moederOnbevoegd := o, anderOnbevoegd := a } : Gezin).gezag = [] ∧
      ({ relatie := .ongehuwd (some { gezag := .andereReden true }) false, moederOnbevoegd := o, anderOnbevoegd := a } : Gezin).gezag = [.voogd] := by cases a <;> cases o <;> decide

/-- **De erkenner heeft het gezag alleen als de moeder na de erkenning onbevoegd wordt (art. 1:253q lid 1), niet als zij dat bij de erkenning al was.** -/
theorem art1_251b_lid1_moederOnbevoegd (v : Voogdijverloop) (o a : Bool) :
    ({ relatie := .ongehuwd (some { gezag := .moederAlleen }) false, moederOnbevoegd := true } : Gezin).gezag = [.andereOuder] ∧
      .andereOuder ∉ ({ relatie := .ongehuwd (some { gezag := .moederSindsBevallingOnbevoegd v }) false, moederOnbevoegd := o, anderOnbevoegd := a } : Gezin).gezag := by
  cases v <;> cases o <;> cases a <;> decide

/-- **Had de moeder het gezag alleen en kwam zij onder curatele, dan heeft zij het niet vanzelf terug als die eindigt**, of het kind nu met vervangende toestemming is erkend, is erkend toen zij nog minderjarig was, of helemaal niet; ook een vader die het van
de rechter kreeg niet. Deelden de ouders het gezag en was alleen een van hen onbevoegd, dan herleeft het wel. -/
@[artikel "1:253q" 1, artikel "1:253q" 5]
theorem art1_253q_lid5_nietVanzelf (o : Bool) :
    ({ relatie := .ongehuwd (some { gezag := .moederAlleen, vervangendeToestemming := true }) false, moederOnbevoegd := o, gezagVerloren := [.moeder] } : Gezin).gezag = [] ∧
      ({ relatie := .ongehuwd (some { gezag := .moederSindsBevallingOnbevoegd .geen }) false, moederOnbevoegd := o, gezagVerloren := [.moeder] } : Gezin).gezag = [] ∧
      ({ relatie := .eenOuder false, moederOnbevoegd := o, gezagVerloren := [.moeder] } : Gezin).gezag = [] ∧
      ({ relatie := .gescheiden true, inAfwijking := some [.andereOuder], anderOnbevoegd := o, gezagVerloren := [.andereOuder] } : Gezin).gezag = [] ∧
      ({ relatie := .gehuwdOfPartners, moederOnbevoegd := o } : Gezin).gezag = if o then [.andereOuder] else [.moeder, .andereOuder] := by cases o <;> decide

/-- **Scheiden verandert niets aan het gezamenlijk gezag, maar geeft het ook niet.** Wordt twee jaar na de scheiding het vaderschap van de ex-man vastgesteld, dan heeft de moeder het gezag alleen. Geeft de rechter het gezag aan de vader
(art. 1:251a), dan heeft hij het. -/
theorem art1_251_lid2_blijft : ({ relatie := .gescheiden true } : Gezin).gezag = [.moeder, .andereOuder] ∧ ({ relatie := .gescheiden false } : Gezin).gezag = [.moeder] ∧
    ({ relatie := .gescheiden true, inAfwijking := some [.andereOuder] } : Gezin).gezag = [.andereOuder] := by decide

/-- **Wie erkent, heeft meteen gezag; wie dat met vervangende toestemming van de rechtbank doet niet**, ook niet als die toestemming juist het belang van het kind diende. Hij moet daarna apart om gezag vragen (art. 1:253c). -/
theorem art1_251b_vervangend :
    ({ relatie := .ongehuwd (some { gezag := .moederAlleen }) false } : Gezin).gezag = [.moeder, .andereOuder] ∧
      ({ relatie := .ongehuwd (some { gezag := .moederAlleen, vervangendeToestemming := true }) false } : Gezin).gezag = [.moeder] := by decide

/-- **Een vader wiens ouderschap de rechter vaststelt, heeft geen gezag**: art. 1:251b noemt alleen de erkenning. -/
theorem art1_251b_vaststelling : ({ relatie := .ongehuwd none false } : Gezin).gezag = [.moeder] := by decide

/-- **De echtgenote die geen moeder is, heeft wel gezag.** Art. 1:253sa geeft het haar van rechtswege, ook als art. 1:198 lid 1 onder b niet geldt omdat de donor bekend is. -/
theorem art1_253sa_geenOuder (d : Dag) :
    ({ geboren := d, partner := some .vrouw } : Geboortesituatie).tweedeOuder = none ∧ ({ relatie := .eenOuder true } : Gezin).gezag = [.moeder, .partnerNietOuder] := ⟨rfl, by decide⟩

/-- **Bij twee gezagsdragers ontstaat er pas een gat als allebei onbevoegd zijn, bij één drager zodra die het is.** -/
theorem art1_253q_gat (g : Gezin) (x : Gezagsdrager) (hx : x = .andereOuder ∨ x = .partnerNietOuder) (hv : g.gezagVerloren = []) :
    (g.inAfwijking.getD g.relatie.dragers = [.moeder, x] → (g.gezag = [] ↔ g.moederOnbevoegd = true ∧ g.anderOnbevoegd = true)) ∧
      (g.inAfwijking.getD g.relatie.dragers = [.moeder] → (g.gezag = [] ↔ g.moederOnbevoegd = true)) := by
  obtain ⟨r, m, a, i, v⟩ := g
  simp only at hv; subst hv
  constructor <;> intro h <;> simp only at h <;> simp only [Gezin.gezag, h] <;> rcases hx with rfl | rfl <;> cases m <;> cases a <;> simp

/-- Art. 1:252 lid 2: waarom de griffier de aantekening van gezamenlijk gezag weigert. De eerste twee zijn onderdeel a, uitgesplitst omdat lid 3 dat doet. -/
@[artikel "1:252" 2]
inductive Aantekeningsweigering where
  | onbevoegdMinderjarigOfCuratele
  | onbevoegdStoornis
  | gezagBeeindigdAndereHeeftHet
  | voogd
  | gezagOntbreekt
  | gezagMetEenAnder
  deriving DecidableEq, Repr

/-- De feiten op het tijdstip van het verzoek om aantekening. -/
@[artikel "1:252" 2]
structure Aantekeningsfeiten where
  /-- Onder a: een van beide ouders is minderjarig of staat onder curatele. -/
  minderjarigOfCuratele : Bool := false
  /-- Onder a: een van beide ouders is onbevoegd door een stoornis van de geestvermogens (art. 1:246). -/
  stoornis : Bool := false
  /-- Onder b: het gezag van een van beide ouders is beëindigd en de andere ouder oefent het uit. -/
  gezagBeeindigdAndereHeeftHet : Bool := false
  voogdBelast : Bool := false
  gezagOntbreekt : Bool := false
  gezagMetEenAnder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:252 lid 2: de gronden waarop de griffier de aantekening weigert. Is er geen, dan tekent hij aan. -/
@[artikel "1:252" 2]
def Aantekeningsfeiten.weigeringen (f : Aantekeningsfeiten) : List Aantekeningsweigering :=
  (if f.minderjarigOfCuratele then [.onbevoegdMinderjarigOfCuratele] else []) ++ (if f.stoornis then [.onbevoegdStoornis] else []) ++
    (if f.gezagBeeindigdAndereHeeftHet then [.gezagBeeindigdAndereHeeftHet] else []) ++ (if f.voogdBelast then [.voogd] else []) ++
    (if f.gezagOntbreekt then [.gezagOntbreekt] else []) ++ (if f.gezagMetEenAnder then [.gezagMetEenAnder] else [])

/-- Art. 1:252 lid 3: beroep alleen als de weigering steunt op een stoornis van de geestvermogens; de andere gronden zijn feiten die de griffier uit de registers haalt. -/
@[artikel "1:252" 3]
def Aantekeningsweigering.beroep : Aantekeningsweigering → Bool
  | .onbevoegdStoornis => true
  | _ => false

/-- **De griffier kan alleen aantekenen als geen van de weigeringsgronden er is; tegen de meeste weigeringen helpt geen beroep.** Wie wordt geweigerd omdat hij minderjarig is of omdat er een voogd is, moet een andere weg nemen. -/
theorem art1_252_lid2_weigering (f : Aantekeningsfeiten) : (f.weigeringen = [] ↔ f = {}) ∧ ({ stoornis := true } : Aantekeningsfeiten).weigeringen.any (·.beroep) = true ∧
    ({ minderjarigOfCuratele := true } : Aantekeningsfeiten).weigeringen.any (·.beroep) = false ∧ ({ voogdBelast := true } : Aantekeningsfeiten).weigeringen.any (·.beroep) = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  obtain ⟨a, b, c, d, e, g⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

/-- Art. 1:252 lid 1: wie de aantekening kan vragen. Alleen samen, alleen zonder huwelijk of partnerschap, en niet als zij het gezag al eens samen hadden. -/
@[artikel "1:252" 1]
def art1_252_kanVragen (beideVragen gehuwdOfPartners gezamenlijkDoorErkenning alEerderGezamenlijk : Bool) : Bool :=
  beideVragen && !gehuwdOfPartners && !gezamenlijkDoorErkenning && !alEerderGezamenlijk

/-- **De aantekening is er een keer**: wie het gezag al eens samen had, kan haar niet opnieuw vragen, en een ouder alleen kan het nooit. -/
theorem art1_252_lid1_eenKeer (h e a : Bool) : art1_252_kanVragen true false false false = true ∧ art1_252_kanVragen true h e true = false ∧ art1_252_kanVragen false h e a = false ∧
    art1_252_kanVragen true true e a = false := by cases h <;> cases e <;> cases a <;> decide

/-! ## Toetsen voor de rechter -/

/-- Hoe de rechter de belangen van het kind weegt. -/
structure Belangenweging where
  /-- Toewijzing is in het belang van het kind (wenselijk). -/
  wenselijk : Bool
  /-- Het belang van het kind verzet zich tegen toewijzing. -/
  verzet : Bool
  /-- Er is gegronde vrees dat de belangen van het kind bij toewijzing worden verwaarloosd. -/
  vreesVerwaarlozing : Bool
  /-- Onaanvaardbaar risico dat het kind klem of verloren raakt, zonder uitzicht op verbetering. -/
  klem : Bool := false
  /-- Alleenhoofdig gezag is anderszins noodzakelijk voor het kind. -/
  noodzakelijkAlleen : Bool := false
  deriving DecidableEq, Repr

/-- De weging spreekt zichzelf niet tegen: verwaarlozing is een vorm van verzet, en wat het belang zich tegen verzet is niet wenselijk. -/
def Belangenweging.samenhangend (b : Belangenweging) : Bool := (!b.vreesVerwaarlozing || b.verzet) && !(b.wenselijk && b.verzet)

/-- **Wat voor een kind wenselijk is, kan niet tegen zijn belang ingaan, en verwaarlozing altijd wel.** Een kind bij wie de overdracht niet wenselijk maar ook niet schadelijk is, is een gewoon geval; daar lopen de maatstaven uiteen. -/
theorem Belangenweging.samenhangend_grenzen (k n : Bool) : (⟨true, true, false, k, n⟩ : Belangenweging).samenhangend = false ∧ (⟨false, false, true, k, n⟩ : Belangenweging).samenhangend = false ∧
    (⟨true, false, false, k, n⟩ : Belangenweging).samenhangend = true ∧ (⟨false, true, true, k, n⟩ : Belangenweging).samenhangend = true ∧ (⟨false, true, false, k, n⟩ : Belangenweging).samenhangend = true ∧
    (⟨false, false, false, k, n⟩ : Belangenweging).samenhangend = true := by cases k <;> cases n <;> decide

/-- De vier maatstaven waarmee titel 14 een verzoek laat beoordelen, van streng naar soepel voor de verzoeker, en de klemtoets voor gezamenlijk gezag. -/
inductive Gezagstoets where
  /-- "Slechts ingewilligd, indien ... in het belang van het kind wenselijk". -/
  | alleenIndienWenselijk
  /-- "Slechts afgewezen, indien het belang van de minderjarige zich verzet". -/
  | tenzijVerzet
  /-- "Slechts afgewezen, indien gegronde vrees bestaat dat ... verwaarloosd". -/
  | tenzijVerwaarlozing
  /-- Gezamenlijk gezag, tenzij klem of verloren, of anderszins noodzakelijk. -/
  | klemcriterium
  deriving DecidableEq, Repr

def Gezagstoets.toewijzen (t : Gezagstoets) (b : Belangenweging) : Bool := match t with
  | .alleenIndienWenselijk => b.wenselijk
  | .tenzijVerzet => !b.verzet
  | .tenzijVerwaarlozing => !b.vreesVerwaarlozing
  | .klemcriterium => !(b.klem || b.noodzakelijkAlleen)

/-- **De toetsen lopen op in soepelheid**: wat langs de strengste komt, komt ook langs de volgende. -/
theorem Gezagstoets.volgorde (b : Belangenweging) (h : b.samenhangend = true) :
    (alleenIndienWenselijk.toewijzen b = true → tenzijVerzet.toewijzen b = true) ∧ (tenzijVerzet.toewijzen b = true → tenzijVerwaarlozing.toewijzen b = true) := by
  obtain ⟨w, v, r, k, n⟩ := b
  revert h; cases w <;> cases v <;> cases r <;> simp [Belangenweging.samenhangend, toewijzen]

/-- Wie het gezag heeft op het moment van een verzoek. -/
inductive HuidigGezag where
  | andereOuder
  | voogd
  | niemand
  deriving DecidableEq, Repr

/-- Verzoeken om (gezamenlijk) gezag in titel 14. -/
@[artikel "1:252" 3, artikel "1:253" 2, artikel "1:253b" 3, artikel "1:253b" 4, artikel "1:253b" 5, artikel "1:253c", artikel "1:253d", artikel "1:253g" 3, artikel "1:253q" 3, artikel "1:253q" 5,
  artikel "1:253t" 3]
inductive Gezagsverzoek where
  /-- Art. 1:252 lid 3: aantekening na een weigering wegens stoornis. -/
  | aantekeningNaWeigering
  /-- Art. 1:253 lid 2: na hertrouwen of verzoening is het gezag voor een van beiden niet herleefd. -/
  | naHertrouwen
  /-- Art. 1:253b lid 3–5: de moeder die bij de bevalling onbevoegd was, terwijl een ander het gezag heeft op het tijdstip dat zij bevoegd wordt. Heeft niemand het dan, dan krijgt zij het van rechtswege (lid 2) en is er niets te verzoeken. -/
  | moederNaOnbevoegdheid (h : HuidigGezag)
  /-- Art. 1:253c lid 1 en 2: gezamenlijk, terwijl de ander niet instemt. `moederBevoegd`: ook de moeder, met wie de andere ouder het gezag zou delen, is bevoegd. -/
  | gezamenlijkZonderInstemming (moederBevoegd : Bool)
  /-- Art. 1:253c lid 3 en 4: de andere ouder wil het gezag alleen. -/
  | inPlaatsVan (h : HuidigGezag)
  /-- Art. 1:253d lid 1 en 2: de voorziening is weggevallen. Lid 4: `intussenAnder` als de andere ouder het gezag voor de beslissing van rechtswege kreeg. -/
  | naOntbreken (intussenAnder : Bool)
  /-- Art. 1:253g lid 3 en 4: de overlevende ouder na de dood van wie het gezag alleen had, ook als die een voogd had aangewezen. -/
  | overlevendeOuder
  /-- Art. 1:253h lid 3: binnen een jaar na het begin van de voogdij van een door de overledene aangewezen voogd. -/
  | binnenJaarNaAangewezenVoogd
  /-- Art. 1:253q lid 3: de andere ouder als de ouder met alleenhoofdig gezag onbevoegd is. -/
  | bijOnbevoegdheidAnder
  /-- Art. 1:253q lid 5: de weer bevoegde ouder. -/
  | weerBevoegd
  /-- Art. 1:253t lid 3: met een ander dan een ouder. -/
  | metEenAnder
  /-- Art. 1:282 lid 3: gezamenlijke voogdij. -/
  | gezamenlijkeVoogdij
  deriving DecidableEq, Repr

/-- De maatstaf per verzoek. -/
@[artikel "1:252" 3, artikel "1:253" 2, artikel "1:253b" 3, artikel "1:253b" 4, artikel "1:253b" 5, artikel "1:253c" 1, artikel "1:253c" 2, artikel "1:253c" 3, artikel "1:253c" 4,
  artikel "1:253d" 1, artikel "1:253d" 2, artikel "1:253d" 4, artikel "1:253g" 3, artikel "1:253g" 4, artikel "1:253h" 3, artikel "1:253q" 3, artikel "1:253q" 5, artikel "1:253t" 3, artikel "1:282" 3]
def Gezagsverzoek.toets : Gezagsverzoek → Gezagstoets
  | .moederNaOnbevoegdheid .andereOuder | .inPlaatsVan .andereOuder | .naOntbreken true => .alleenIndienWenselijk
  | .overlevendeOuder | .binnenJaarNaAangewezenVoogd | .bijOnbevoegdheidAnder | .weerBevoegd => .tenzijVerzet
  | .gezamenlijkZonderInstemming _ => .klemcriterium
  | _ => .tenzijVerwaarlozing

/-- Kan dit verzoek toegewezen worden? Art. 1:253b lid 3, 1:253c lid 1 en 1:253d lid 1 geven het aan "de tot het gezag bevoegde ouder"; wie volgens art. 1:246 onbevoegd is, kan het gezag in geen enkel geval krijgen. `bevoegd`: wie het gezag krijgt, is
bevoegd. Bij gezamenlijk gezag met de moeder (art. 1:253c) moet ook zij dat zijn, en vragen beide ouders het samen na art. 1:253d, dan zegt `bevoegd` dat zij het allebei zijn. Daarna geldt de maatstaf van het verzoek. -/
@[artikel "1:246", artikel "1:253b" 3, artikel "1:253c" 1, artikel "1:253d" 1]
def Gezagsverzoek.toewijzen (v : Gezagsverzoek) (bevoegd : Bool) (b : Belangenweging) : Bool :=
  bevoegd && v != .moederNaOnbevoegdheid .niemand && v != .gezamenlijkZonderInstemming false && v.toets.toewijzen b

/-- **Een ouder die minderjarig is of onder curatele staat, krijgt het gezag ook niet als dat voor het kind het beste zou zijn.** -/
theorem gezagsverzoek_onbevoegd (v : Gezagsverzoek) (b : Belangenweging) : v.toewijzen false b = false ∧
    (Gezagsverzoek.moederNaOnbevoegdheid .voogd).toewijzen true b = !b.vreesVerwaarlozing ∧ (Gezagsverzoek.moederNaOnbevoegdheid .niemand).toewijzen true b = false := by
  refine ⟨rfl, ?_, rfl⟩; simp [Gezagsverzoek.toewijzen, Gezagsverzoek.toets, Gezagstoets.toewijzen]

/-- **Tegen een voogd staat een ouder sterker dan tegen de andere ouder.** Bij dezelfde weging (niet wenselijk, geen verwaarlozing) neemt hij het gezag van een voogd over, niet dat van de andere ouder. -/
theorem art1_253c_voogdOfOuder (b : Belangenweging) (w : b.wenselijk = false) (v : b.vreesVerwaarlozing = false) :
    (Gezagsverzoek.inPlaatsVan .voogd).toets.toewijzen b = true ∧ (Gezagsverzoek.inPlaatsVan .andereOuder).toets.toewijzen b = false := by
  simp [Gezagsverzoek.toets, Gezagstoets.toewijzen, w, v]

/-- Art. 1:253d lid 3: vragen beide ouders het gezag ieder voor zich, dan krijgt degene het "wiens gezag over het kind hij het meeste in het belang van het kind oordeelt". De getallen zeggen hoe zwaar de rechter het belang bij elk van beiden weegt.
Bij een gelijk belang geeft de tekst geen antwoord: `none`. -/
@[artikel "1:253d" 3]
def art1_253d_lid3_toegewezen (belangBijMoeder belangBijAndere : Nat) : Option Gezagsdrager :=
  if belangBijAndere < belangBijMoeder then some .moeder else if belangBijMoeder < belangBijAndere then some .andereOuder else none

/-- **Geen van beide ouders heeft voorrang**: bij een gelijk belang wijst de wet niemand aan. -/
theorem art1_253d_lid3_gelijk (n : Nat) : art1_253d_lid3_toegewezen n n = none ∧ art1_253d_lid3_toegewezen (n + 1) n = some .moeder ∧ art1_253d_lid3_toegewezen n (n + 1) = some .andereOuder := by
  simp [art1_253d_lid3_toegewezen]

/-- **Is het gezag weggevallen, dan krijgt een ouder het tenzij het kind verwaarloosd dreigt te worden; heeft de andere ouder het intussen van rechtswege, dan alleen als dat voor het kind wenselijk is.** Wie te lang wacht, staat dus zwakker. -/
@[artikel "1:253d" 2, artikel "1:253d" 4]
theorem art1_253d_lid4_intussen (b : Belangenweging) (w : b.wenselijk = false) (v : b.vreesVerwaarlozing = false) :
    (Gezagsverzoek.naOntbreken false).toewijzen true b = true ∧ (Gezagsverzoek.naOntbreken true).toewijzen true b = false := by
  simp [Gezagsverzoek.toewijzen, Gezagsverzoek.toets, Gezagstoets.toewijzen, w, v]

/-- Wie om gezag vraagt naar art. 1:253c. -/
@[artikel "1:253c" 1, artikel "1:253c" 5]
inductive Verzoeker253c where
  /-- `ooitSamenMetMoeder`: hij heeft het gezag al eens gezamenlijk met de moeder uitgeoefend. -/
  | andereOuder (bevoegd ooitSamenMetMoeder : Bool)
  /-- De moeder uit wie het kind is geboren; de gegevens gaan over de andere ouder. -/
  | moeder (andereBevoegd ooitSamenMetAndere : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:253c lid 1 en 5: wie dit verzoek kan doen. De andere ouder als hij bevoegd is en "nimmer het gezag gezamenlijk met de moeder" heeft uitgeoefend, om gezamenlijk of alleen gezag; de moeder alleen om
gezamenlijk gezag "als bedoeld in het eerste lid", dus met een andere ouder die aan dezelfde eisen voldoet. -/
@[artikel "1:253c" 1, artikel "1:253c" 5]
def Verzoeker253c.kan (v : Verzoeker253c) (omGezamenlijk : Bool) : Bool := match v with
  | .andereOuder bevoegd ooit => bevoegd && !ooit
  | .moeder bevoegd ooit => omGezamenlijk && bevoegd && !ooit
  | .ander => false

/-- **Wie het gezag ooit met de moeder deelde, kan niet meer langs art. 1:253c**; hij moet wijziging van de latere beslissing vragen (art. 1:253o). De moeder kan de andere ouder langs deze weg wel gezag geven, maar zichzelf niet alleen. -/
theorem art1_253c_wie (g : Bool) : (Verzoeker253c.andereOuder true false).kan g = true ∧ (Verzoeker253c.andereOuder true true).kan g = false ∧ (Verzoeker253c.andereOuder false false).kan g = false ∧
    (Verzoeker253c.moeder true false).kan g = g ∧ Verzoeker253c.ander.kan g = false := by cases g <;> decide

/-- **Wat de andere ouder niet kan vragen, kan de moeder ook niet voor hem vragen.** Lid 5 verruimt wie het verzoek doet, niet om welke ouder het gaat: om gezamenlijk gezag kan zij precies vragen wanneer hij dat zelf kan. -/
@[artikel "1:253c" 5]
theorem art1_253c_lid5_zelfdeOuder (bevoegd ooit : Bool) : (Verzoeker253c.moeder bevoegd ooit).kan true = (Verzoeker253c.andereOuder bevoegd ooit).kan true ∧ (Verzoeker253c.moeder bevoegd ooit).kan false = false := by
  cases bevoegd <;> cases ooit <;> decide

/-- Art. 1:253c met 1:246: kan de rechtbank dit verzoek toewijzen, afgezien van de maatstaf? Lid 1 en 5 stellen aan wie vraagt geen eis over de bevoegdheid van de moeder, maar wie onbevoegd is, kan niet met gezag worden belast. Voor gezamenlijk gezag moet
dus ook de moeder bevoegd zijn. -/
@[artikel "1:246", artikel "1:253c" 1, artikel "1:253c" 5]
def Verzoeker253c.toewijsbaar (v : Verzoeker253c) (omGezamenlijk moederBevoegd : Bool) : Bool := v.kan omGezamenlijk && (!omGezamenlijk || moederBevoegd)

/-- **Een moeder van zeventien kan om gezamenlijk gezag met de vader vragen, maar de rechter kan het haar pas geven als zij achttien of meerderjarig verklaard is (art. 1:253ha).** De vader kan het gezag intussen wel alleen krijgen. -/
@[artikel "1:246", artikel "1:253c" 1]
theorem art1_253c_moederOnbevoegd (v : Verzoeker253c) : v.toewijsbaar true false = false ∧ (Verzoeker253c.moeder true false).kan true = true ∧ (Verzoeker253c.moeder true false).toewijsbaar true true = true ∧
    (Verzoeker253c.andereOuder true false).toewijsbaar false false = true ∧ (Verzoeker253c.andereOuder false false).toewijsbaar true true = false := by
  refine ⟨by simp [Verzoeker253c.toewijsbaar], by decide, by decide, by decide, by decide⟩

/-- **Ook als het kind niet klem zit, krijgt de vader geen gezamenlijk gezag met een moeder die onbevoegd is.** Zijn beiden bevoegd en stemt een van hen niet in, dan beslist het klemcriterium. -/
@[artikel "1:246", artikel "1:253c" 1, artikel "1:253c" 2]
theorem art1_253c_lid2_beidenBevoegd (vader moeder : Bool) (b : Belangenweging) :
    (Gezagsverzoek.gezamenlijkZonderInstemming moeder).toewijzen vader b = ((Verzoeker253c.andereOuder vader false).toewijsbaar true moeder && !(b.klem || b.noodzakelijkAlleen)) ∧
      (Gezagsverzoek.gezamenlijkZonderInstemming false).toewijzen vader b = false := by
  cases vader <;> cases moeder <;> simp [Gezagsverzoek.toewijzen, Gezagsverzoek.toets, Gezagstoets.toewijzen, Verzoeker253c.toewijsbaar, Verzoeker253c.kan]

/-- Art. 1:253e: wordt het gezag aan de een gegeven, dan verliest de ander het, behalve bij gezamenlijk gezag. -/
@[artikel "1:253e"]
def art1_253e_nieuwGezag (gezamenlijkToegewezen : Bool) (verzoeker : Gezagsdrager) : List Gezagsdrager := if gezamenlijkToegewezen then [.moeder, .andereOuder] else [verzoeker]

/-- **Krijgt de ene ouder het gezag alleen, dan verliest de andere het**; bij gezamenlijk gezag niet. -/
theorem art1_253e_verliest (v : Gezagsdrager) : art1_253e_nieuwGezag false .andereOuder = [.andereOuder] ∧ art1_253e_nieuwGezag true v = [.moeder, .andereOuder] := ⟨rfl, rfl⟩

/-! ## Gezag na scheiding, hertrouwen en overlijden (art. 1:251a, 1:253, 1:253f–1:253h, 1:253n–1:253p) -/

/-- Art. 1:251a lid 1: na scheiding gaat het gezag alleen naar één ouder bij klem of verloren of als dat anderszins noodzakelijk is. -/
@[artikel "1:251a" 1, artikel "1:253n" 2]
def art1_251a_eenhoofdig (b : Belangenweging) : Bool := b.klem || b.noodzakelijkAlleen

/-- **Gezamenlijk gezag is aan beide kanten het uitgangspunt.** Het beëindigen na scheiding (art. 1:251a) en het weigeren van gezamenlijk gezag aan een ongehuwde ouder (art. 1:253c lid 2) vragen precies hetzelfde. -/
theorem art1_251a_zelfdeMaat (b : Belangenweging) (m : Bool) : art1_251a_eenhoofdig b = !(Gezagsverzoek.gezamenlijkZonderInstemming m).toets.toewijzen b := by
  simp [art1_251a_eenhoofdig, Gezagsverzoek.toets, Gezagstoets.toewijzen]

/-- Hoe de rechter tot een beslissing over eenhoofdig gezag komt. -/
@[artikel "1:251a" 1, artikel "1:251a" 2, artikel "1:251a" 3, artikel "1:251a" 4]
inductive AanleidingGezag where
  /-- Lid 1 en 2: op verzoek van een of beide ouders, bij de scheiding of later. -/
  | ouder
  /-- Lid 3: aanvulling van een eerdere beslissing op grond van lid 1, op verzoek van een ouder of de raad of ambtshalve; `alleKinderen`: die betrof alle kinderen. -/
  | aanvulling (eerdereBeslissing alleKinderen : Bool)
  /-- Lid 4: de rechter blijkt dat het kind er prijs op stelt; twaalf jaar of ouder, of jonger en in staat tot een redelijke waardering van zijn belangen. -/
  | kind (steltPrijsOp : Bool) (leeftijd : Nat) (redelijkeWaardering : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:251a lid 1, 3 en 4: kan de rechter langs deze weg over eenhoofdig gezag beslissen? De grond is `art1_251a_eenhoofdig`. -/
@[artikel "1:251a" 1, artikel "1:251a" 2, artikel "1:251a" 3, artikel "1:251a" 4]
def AanleidingGezag.kan : AanleidingGezag → Bool
  | .ouder => true
  | .aanvulling eerder alle => eerder && !alle
  | .kind prijs l r => prijs && (decide (12 ≤ l) || r)

/-- **De rechter kan uit zichzelf alleen beslissen voor een kind dat bij een eerdere beslissing is vergeten, of op wens van het kind.** Op verzoek van een ouder kan het altijd. Een kind van elf dat zijn belangen kan waarderen, telt dan net zo goed. -/
theorem art1_251a_ambtshalve (l : Nat) (r : Bool) : (AanleidingGezag.aanvulling true false).kan = true ∧ (AanleidingGezag.aanvulling true true).kan = false ∧ (AanleidingGezag.aanvulling false false).kan = false ∧
    (AanleidingGezag.kind false l r).kan = false ∧ (AanleidingGezag.kind true 12 false).kan = true ∧ (AanleidingGezag.kind true 11 r).kan = r ∧ AanleidingGezag.ouder.kan = true := by
  cases r <;> simp [AanleidingGezag.kan]

/-- De beschikking waarin over het gezag wordt beslist. -/
@[artikel "1:251a" 2]
inductive Gezagsbeschikking where
  | scheidingVanTafelEnBed
  | echtscheiding
  | ontbindingNaScheidingVanTafelEnBed
  /-- `naScheiding`: gegeven na een van de andere drie. -/
  | andere (naScheiding : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:251a lid 2: in welke beschikking eenhoofdig gezag kan worden bepaald: "bij de beschikking houdende scheiding van tafel en bed, echtscheiding dan wel ontbinding van het huwelijk na scheiding van tafel en bed of bij latere beschikking". -/
@[artikel "1:251a" 2]
def Gezagsbeschikking.kan251a : Gezagsbeschikking → Bool
  | .scheidingVanTafelEnBed | .echtscheiding | .ontbindingNaScheidingVanTafelEnBed => true
  | .andere naScheiding => naScheiding

/-- Hoe de ouders weer bij elkaar komen. -/
@[artikel "1:253" 1, artikel "1:253" 3, artikel "1:253" 4]
inductive Hereniging where
  /-- Lid 1: gewezen echtgenoten hertrouwen met elkaar of gaan een geregistreerd partnerschap aan. -/
  | gewezenEchtgenoten
  /-- Lid 3: door verzoening eindigt een scheiding van tafel en bed. -/
  | verzoening
  /-- Lid 4: gewezen geregistreerde partners gaan opnieuw een partnerschap aan of trouwen; `oefendenSamenUit`: "die gezamenlijk gezag uitoefenden over het kind". -/
  | gewezenPartners (oefendenSamenUit : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:253 lid 1, 3 en 4: herleeft het gezamenlijk gezag van rechtswege? Alleen als "onmiddellijk daaraan voorafgaande één der echtgenoten het gezag" uitoefende (`eenHadGezag`), en niet als een van hen onbevoegd is, zijn gezag is beëindigd of het
met een ander dan een ouder wordt uitgeoefend. -/
@[artikel "1:253" 1, artikel "1:253" 3, artikel "1:253" 4]
def Hereniging.herleeft (h : Hereniging) (eenHadGezag onbevoegd beeindigd metEenAnder : Bool) : Bool :=
  h != .gewezenPartners false && eenHadGezag && !(onbevoegd || beeindigd || metEenAnder)

/-- **Heeft een voogd het gezag, dan krijgen ouders het door te hertrouwen niet terug**, ook niet als zij weer bevoegd zijn. Partners die het gezag nooit samen hadden, krijgen het door een nieuw partnerschap evenmin langs deze weg. -/
theorem art1_253_nietHerleven (h : Hereniging) (e o b m : Bool) : h.herleeft false o b m = false ∧ (Hereniging.gewezenPartners false).herleeft e o b m = false ∧ Hereniging.verzoening.herleeft true false false false = true ∧
    (Hereniging.gewezenPartners true).herleeft true false false false = true ∧ Hereniging.gewezenEchtgenoten.herleeft true true false false = false ∧ Hereniging.gewezenEchtgenoten.herleeft true false true false = false ∧
    Hereniging.gewezenEchtgenoten.herleeft true false false true = false := by
  refine ⟨by simp [Hereniging.herleeft], by simp [Hereniging.herleeft], ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Hertrouwen geeft niet altijd gezamenlijk gezag**: herleefde het niet, dan houdt de ouder die het had het alleen, al zegt art. 1:251 lid 1 dat ouders het tijdens hun huwelijk samen hebben. De ander kan erom vragen (art. 1:253 lid 2). -/
theorem art1_253_lid2_alleen : ({ relatie := .gehuwdOfPartners, inAfwijking := some [.moeder] } : Gezin).gezag = [.moeder] ∧ ({ relatie := .gehuwdOfPartners } : Gezin).gezag = [.moeder, .andereOuder] := by decide

/-- Art. 1:253f en 1:253g lid 1 en 2 en 1:253x lid 1: wat er na de dood van een gezagsdrager gebeurt. -/
@[artikel "1:253f", artikel "1:253g" 1, artikel "1:253g" 2, artikel "1:253x" 1]
inductive NaOverlijden where
  /-- Art. 1:253f: de overlevende ouder die ook gezag had, houdt het van rechtswege alleen. -/
  | ouderHoudtGezag
  /-- Art. 1:253x lid 1: de ander wordt van rechtswege voogd. -/
  | anderWordtVoogd
  /-- Art. 1:253g: de rechter beslist, op verzoek van de raad of de ouder of ambtshalve. -/
  | rechterBeslist
  /-- De overledene had geen gezag; wie het had, houdt het. -/
  | ongewijzigd
  deriving DecidableEq, Repr

/-- Art. 1:253f, 1:253g lid 1 en 1:253x: het gezag na de dood van een ouder. Art. 1:253g geldt alleen als degene overlijdt "die het gezag over hun minderjarige kinderen alleen uitoefent". `overlevendeOuderHadGezag` en `anderHadGezag`: wie het samen
met de overledene uitoefende. -/
@[artikel "1:253f", artikel "1:253g" 1, artikel "1:253x" 1, artikel "1:253x" 3]
def naOverlijden (overlevendeOuderHadGezag anderHadGezag : Bool) (overledeneHadGezag : Bool := true) : NaOverlijden :=
  if overlevendeOuderHadGezag then .ouderHoudtGezag else if !overledeneHadGezag then .ongewijzigd else if anderHadGezag then .anderWordtVoogd else .rechterBeslist

/-- **Sterft een ouder zonder gezag terwijl een voogd het gezag heeft, dan verandert er niets.** Alleen de dood van wie het gezag alleen had, laat een gat dat de rechter vult. -/
theorem art1_253g_lid1_zonderGezag (a : Bool) : naOverlijden false a false = .ongewijzigd ∧ naOverlijden false false = .rechterBeslist := by cases a <;> decide

/-- Wie de rechter vraagt om na een overlijden in het gezag te voorzien. -/
@[artikel "1:253g" 2, artikel "1:253h" 2, artikel "1:253x" 2]
inductive Overlijdensverzoeker where
  | raad
  | overlevendeOuder
  | ambtshalve
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:253g lid 2: de rechter voorziet "op verzoek van de raad voor de kinderbescherming, de overlevende ouder of ambtshalve". -/
@[artikel "1:253g" 2]
def Overlijdensverzoeker.kan253g (v : Overlijdensverzoeker) : Bool := v != .ander

/-- Art. 1:253x lid 2: heeft de ander na het overlijden van rechtswege de voogdij, dan kan de rechtbank "op verzoek van de overlevende ouder te allen tijde bepalen dat deze, mits daartoe bevoegd, alsnog met het gezag wordt belast". Een maatstaf noemt het lid
niet. -/
@[artikel "1:253x" 2]
def art1_253x_lid2_kan (v : Overlijdensverzoeker) (bevoegd : Bool) : Bool := v == .overlevendeOuder && bevoegd

/-- Art. 1:253x lid 3: na het overlijden van een ouder die het gezag met een ander dan een ouder deelde, zijn art. 1:253g en 1:253h niet van toepassing. Welke maatstaf geldt voor de overlevende ouder? `none`: de wet noemt er geen. -/
@[artikel "1:253g" 3, artikel "1:253x" 3]
def overlevendeOuderToets (anderHadGezag : Bool) : Option Gezagstoets := if anderHadGezag then none else some Gezagsverzoek.overlevendeOuder.toets

/-- **Sterft een ouder die het gezag met zijn nieuwe partner deelde, dan gaat die partner voor de andere ouder.** Die ouder kan wel altijd alsnog gezag vragen (art. 1:253x lid 2), maar de soepele toets van art. 1:253g geldt dan niet (lid 3). De raad kan
het niet voor hem vragen. -/
@[artikel "1:253x" 2, artikel "1:253x" 3]
theorem art1_253x_partnerVoor (b : Bool) : naOverlijden false true = .anderWordtVoogd ∧ naOverlijden false false = .rechterBeslist ∧ art1_253x_lid2_kan .overlevendeOuder b = b ∧
    overlevendeOuderToets true = none ∧ overlevendeOuderToets false = some .tenzijVerzet ∧ art1_253x_lid2_kan .raad b = false ∧ Overlijdensverzoeker.raad.kan253g = true ∧ Overlijdensverzoeker.ander.kan253g = false := by
  cases b <;> decide

/-- De grond om een beslissing over gezag te wijzigen: gewijzigde omstandigheden of onjuiste of onvolledige gegevens. Art. 1:253h lid 2, 1:253n lid 1 (ook bij gezag met een ander, art.
1:253v lid 3), 1:253o en 1:277 lid 2. Art. 1:253v lid 4 kent alleen het eerste: `art1_253v_lid4_kan`. -/
@[artikel "1:253h" 2, artikel "1:253n" 1, artikel "1:253o", artikel "1:277" 2]
def wijzigingsgrond (omstandighedenGewijzigd onjuisteGegevens : Bool) : Bool := omstandighedenGewijzigd || onjuisteGegevens

/-- Art. 1:253h lid 1 tot en met 3: kan de rechter de overlevende ouder alsnog met het gezag belasten in plaats van de voogd? Alleen op diens eigen verzoek en "mits deze daartoe bevoegd is". Was de voogd door de overledene aangewezen (art. 1:292) en is het
verzoek binnen een jaar na het begin van de voogdij gedaan, dan volgt toewijzing tenzij het belang van het kind zich verzet; anders is een wijzigingsgrond nodig, en dan "kan" de rechter het. -/
@[artikel "1:253h" 1, artikel "1:253h" 2, artikel "1:253h" 3]
def art1_253h_alsnog (door : Overlijdensverzoeker) (bevoegd aangewezenDoorOverledene : Bool) (voogdijBegonnen verzoek : Dag) (b : Belangenweging) (omstandighedenGewijzigd onjuisteGegevens : Bool) : Bool :=
  door == .overlevendeOuder && bevoegd &&
    if aangewezenDoorOverledene && decide (verzoek ≤ Kalender.jarenLater voogdijBegonnen 1) then Gezagsverzoek.binnenJaarNaAangewezenVoogd.toets.toewijzen b
    else wijzigingsgrond omstandighedenGewijzigd onjuisteGegevens

/-- **Een voogd uit het testament van de overledene is het eerste jaar makkelijker te vervangen dan een voogd die de rechter koos.** In het eerste geval is er geen nieuwe omstandigheid nodig. Een onbevoegde ouder lukt het in geen van beide. -/
theorem art1_253h_eersteJaar (b : Belangenweging) (h : b.verzet = false) (v : Dag) (hj : v ≤ Kalender.jarenLater v 1) (a g o : Bool) :
    art1_253h_alsnog .overlevendeOuder true true v v b false false = true ∧ art1_253h_alsnog .overlevendeOuder true false v v b g o = (g || o) ∧
    art1_253h_alsnog .overlevendeOuder false a v v b g o = false ∧ art1_253h_alsnog .raad true a v v b g o = false := by
  simp [art1_253h_alsnog, wijzigingsgrond, Gezagsverzoek.toets, Gezagstoets.toewijzen, h, hj]

/-- Art. 1:253p, 1:253u, 1:253y, 1:280 onder b en 1:281: vanaf wanneer een beslissing over gezag of voogdij werkt: zodra zij in kracht van gewijsde is, of de dag na verstrekking of verzending als zij uitvoerbaar bij voorraad is. Art. 1:253p
lid 2: na een scheiding niet voor de inschrijving van de scheiding. -/
@[artikel "1:253p" 1, artikel "1:253p" 2, artikel "1:253u", artikel "1:253y" 1, artikel "1:253y" 2, artikel "1:280", artikel "1:281" 1, artikel "1:281" 2]
def gezagsingang (gewijsde : Dag) (voorraadVerzonden : Option Dag) (inschrijvingScheiding : Dag := 0) : Dag :=
  max ((voorraadVerzonden.map (· + 1)).getD gewijsde) inschrijvingScheiding

/-- Eenhoofdig gezag na scheiding begint nooit voordat de scheiding een feit is, hoe snel de beschikking ook uitvoerbaar is. -/
theorem art1_253p_nietVoorScheiding (g : Dag) (v : Option Dag) (i : Dag) : i ≤ gezagsingang g v i := Nat.le_max_right _ _

/-- **De rechter kan in de echtscheidingsbeschikking al over het gezag beslissen, maar voor de inschrijving van de scheiding verandert er niets.** Zonder scheiding kan het niet. -/
theorem art1_251a_lid2_wanneer (g : Dag) (v : Option Dag) (i : Dag) : Gezagsbeschikking.echtscheiding.kan251a = true ∧ i ≤ gezagsingang g v i ∧ (Gezagsbeschikking.andere true).kan251a = true ∧
    (Gezagsbeschikking.andere false).kan251a = false := ⟨rfl, art1_253p_nietVoorScheiding g v i, rfl, rfl⟩

/-- Waarop het gezamenlijk gezag van de ouders berust. -/
@[artikel "1:253n" 1]
inductive Gezamenlijkegrondslag where
  /-- Art. 1:251 lid 2. -/
  | naScheiding
  /-- Art. 1:251b lid 1. -/
  | erkenning
  /-- Art. 1:252 lid 1. -/
  | aantekening
  /-- Art. 1:253q lid 5: na onbevoegdheid. -/
  | naOnbevoegdheid
  /-- Art. 1:277 lid 1: herstel na beëindiging. -/
  | herstel
  /-- Art. 1:253c of 1:253d: een beslissing van de rechter op verzoek van een ouder. -/
  | verzoek253cOf253d
  deriving DecidableEq, Repr

/-- Art. 1:253n lid 1: het gezamenlijk gezag dat dit lid noemt: dat van "de artikelen 251, tweede lid, 251b, eerste lid, 252, eerste lid, 253q, vijfde lid, of 277, eerste lid". -/
@[artikel "1:253n" 1]
def Gezamenlijkegrondslag.in253n : Gezamenlijkegrondslag → Bool
  | .naScheiding | .erkenning | .aantekening | .naOnbevoegdheid | .herstel => true
  | .verzoek253cOf253d => false

/-- Een verzoek om het gezamenlijk gezag van ouders te beëindigen. -/
@[artikel "1:253n" 1, artikel "1:253n" 2]
structure Beeindigingsverzoek253n where
  grondslag : Gezamenlijkegrondslag
  /-- "Op verzoek van de niet met elkaar gehuwde ouders of een van hen". -/
  doorOuder : Bool := true
  gehuwdMetElkaar : Bool := false
  omstandighedenGewijzigd : Bool := false
  onjuisteGegevens : Bool := false
  weging : Belangenweging
  deriving DecidableEq, Repr

/-- Art. 1:253n: kan de rechtbank het gezamenlijk gezag beëindigen? Nodig is een wijzigingsgrond (lid 1) én, omdat lid 2 art. 1:251a lid 1 van overeenkomstige toepassing verklaart, klem of verloren of een andere noodzaak. De rechtbank bepaalt dan wie van de
ouders het gezag over ieder kind krijgt. -/
@[artikel "1:253n" 1, artikel "1:253n" 2]
def Beeindigingsverzoek253n.kan (v : Beeindigingsverzoek253n) : Bool :=
  v.grondslag.in253n && v.doorOuder && !v.gehuwdMetElkaar && wijzigingsgrond v.omstandighedenGewijzigd v.onjuisteGegevens && art1_251a_eenhoofdig v.weging

/-- Art. 1:253n lid 2: van art. 1:251a gelden "het eerste en derde lid": op verzoek van een ouder en als aanvulling voor een vergeten kind, niet op wens van het kind (lid 4). -/
@[artikel "1:253n" 2]
def art1_253n_aanleiding : AanleidingGezag → Bool
  | .kind .. => false
  | a => a.kan

/-- **Gezamenlijk gezag eindigt niet alleen omdat de omstandigheden zijn veranderd, en ook niet alleen omdat het kind klem zit: beide zijn nodig.** Een kind van twaalf kan de rechter na de scheiding er ambtshalve toe brengen, maar niet langs art. 1:253n. -/
theorem art1_253n_beide (v : Beeindigingsverzoek253n) : (v.omstandighedenGewijzigd = false → v.onjuisteGegevens = false → v.kan = false) ∧ (art1_251a_eenhoofdig v.weging = false → v.kan = false) ∧
    art1_253n_aanleiding (.kind true 12 true) = false ∧ (AanleidingGezag.kind true 12 true).kan = true ∧ art1_253n_aanleiding (.aanvulling true false) = true := by
  refine ⟨fun a b => ?_, fun a => ?_, rfl, rfl, rfl⟩ <;> simp [Beeindigingsverzoek253n.kan, wijzigingsgrond, *]

/-- **Zit het kind klem en zijn de omstandigheden veranderd, dan kan een van de ouders het gezamenlijk gezag laten beëindigen, of het nu na een scheiding, door erkenning of door aantekening ontstond, maar niet zolang zij met elkaar getrouwd zijn.** -/
@[artikel "1:253n" 1]
theorem art1_253n_lid1_nietGehuwd (g : Gezamenlijkegrondslag) (w v r : Bool) (h : g ≠ .verzoek253cOf253d) : let verzoek (gehuwd : Bool) : Beeindigingsverzoek253n :=
      { grondslag := g, gehuwdMetElkaar := gehuwd, omstandighedenGewijzigd := true, weging := ⟨w, v, r, true, false⟩ }
    (verzoek false).kan = true ∧ (verzoek true).kan = false := by
  cases g <;> simp_all [Beeindigingsverzoek253n.kan, Gezamenlijkegrondslag.in253n, wijzigingsgrond, art1_251a_eenhoofdig]

/-- **Kregen ongehuwde ouders het gezamenlijk gezag van de rechter volgens art. 1:253c, dan noemt art. 1:253n dat niet**, hoe klem het kind ook zit. -/
theorem art1_253n_253cOntbreekt (v : Beeindigingsverzoek253n) (h : v.grondslag = .verzoek253cOf253d) : v.kan = false := by simp [Beeindigingsverzoek253n.kan, h, Gezamenlijkegrondslag.in253n]

/-- Art. 1:253o: kan de rechtbank een beslissing wijzigen waarbij een ouder alleen met het gezag is belast? Alleen als zij is gegeven volgens de paragrafen 1, 2 en 2a van de titel (art. 1:251 tot en met 1:253a en 1:253b tot en met 1:253ha, zonder paragraaf 1a)
of art. 1:253n, "op verzoek van de ouders of van een van hen" en met een wijzigingsgrond. `gegevenOp`: het artikel waarop de beslissing berust. -/
@[artikel "1:253o"]
def art1_253o_wijzigen (gegevenOp : String) (ouderAlleenBelast doorOuder omstandighedenGewijzigd onjuisteGegevens : Bool) : Bool :=
  ["1:251", "1:251a", "1:251b", "1:252", "1:253", "1:253a", "1:253b", "1:253c", "1:253d", "1:253e", "1:253f", "1:253g", "1:253h", "1:253ha", "1:253n"].contains gegevenOp &&
    ouderAlleenBelast && doorOuder && wijzigingsgrond omstandighedenGewijzigd onjuisteGegevens

/-- **Wie bij de scheiding het gezag verloor, kan het met nieuwe omstandigheden terugvragen; de raad of een grootouder kan dat niet voor hem.** Een beslissing na onbevoegdheid (art. 1:253q) valt buiten dit artikel. -/
theorem art1_253o_wie (o g : Bool) : art1_253o_wijzigen "1:251a" true true true false = true ∧ art1_253o_wijzigen "1:253n" true true false true = true ∧ art1_253o_wijzigen "1:251a" true false o g = false ∧
    art1_253o_wijzigen "1:251a" true true false false = false ∧ art1_253o_wijzigen "1:251a" false true o g = false ∧ art1_253o_wijzigen "1:253q" true true o g = false := by cases o <;> cases g <;> decide

/-! ## Geschillen (art. 1:253a) -/

/-- De rechter bij wie een geschil over het gezag hoort. -/
@[artikel "1:253a" 1, artikel "1:253i" 2]
inductive Geschilrechter where
  | rechtbank
  | kantonrechter
  deriving DecidableEq, Repr

/-- Een geschil tussen ouders over de uitoefening van het gezag. -/
@[artikel "1:253a" 1, artikel "1:253i" 2]
structure Gezagsgeschil where
  gezamenlijkGezag : Bool := true
  /-- "Op verzoek van de ouders of van een van hen". -/
  doorOuder : Bool := true
  /-- Het gaat over het bewind over het vermogen van het kind of zijn vertegenwoordiging in burgerlijke handelingen. -/
  overBewind : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:253a lid 1 en 1:253i lid 2: wie het geschil beslist: de rechtbank, maar over bewind en vertegenwoordiging de kantonrechter. `none`: er is geen geschil dat voorgelegd kan worden. -/
@[artikel "1:253a" 1, artikel "1:253i" 2]
def Gezagsgeschil.rechter (g : Gezagsgeschil) : Option Geschilrechter :=
  if g.gezamenlijkGezag && g.doorOuder then some (if g.overBewind then .kantonrechter else .rechtbank) else none

/-- Art. 1:253a lid 1, tweede zin: mag de rechter deze beslissing geven? Hij neemt "een zodanige beslissing als haar in het belang van het kind wenselijk voorkomt"; aan wat de ouders voorstellen is hij niet gebonden. `b` weegt de beslissing zelf. -/
@[artikel "1:253a" 1]
def Gezagsgeschil.magBeslissen (g : Gezagsgeschil) (b : Belangenweging) : Bool := g.rechter.isSome && Gezagstoets.alleenIndienWenselijk.toewijzen b

/-- **Ruzie over de school gaat naar de rechtbank, ruzie over het spaargeld naar de kantonrechter.** Heeft een ouder het gezag alleen, dan valt er niets voor te leggen. -/
theorem art1_253a_lid1_rechter (g : Gezagsgeschil) (b : Belangenweging) : ({} : Gezagsgeschil).rechter = some .rechtbank ∧ ({ overBewind := true } : Gezagsgeschil).rechter = some .kantonrechter ∧
    ({ g with gezamenlijkGezag := false } : Gezagsgeschil).rechter = none ∧ ({ g with doorOuder := false } : Gezagsgeschil).rechter = none ∧ ({} : Gezagsgeschil).magBeslissen b = b.wenselijk := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩; simp [Gezagsgeschil.rechter]

/-- Art. 1:253a lid 2: wat een regeling kan bevatten. Wanneer elk onderdeel kan: `Gezagsregeling.vaststelbaar` in `GezagKoppelingen.lean`. -/
@[artikel "1:253a" 2]
inductive Gezagsregeling where
  | zorgverdeling
  /-- Met overeenkomstige toepassing van art. 1:377a lid 3. -/
  | tijdelijkContactverbod
  | hoofdverblijfplaats
  | informatieEnRaadpleging
  | informatieDoorDerden
  deriving DecidableEq, Repr

/-- Art. 1:253a lid 3: rust op de ouders de plicht van art. 1:247a en is er geen ouderschapsplan, dan houdt de rechter de beslissing op een verzoek om een regeling (lid 2) ambtshalve aan, tenzij het belang van het kind vergt dat hij beslist. -/
@[artikel "1:253a" 3]
def art1_253a_aanhouden (verzoekOmRegeling gezamenlijkGezag : Bool) (e : Ouderseinde) (planErIs belangKindVergtBeslissing : Bool) : Bool :=
  verzoekOmRegeling && art1_247a_plan gezamenlijkGezag e && !planErIs && !belangKindVergtBeslissing

/-- **Zonder ouderschapsplan wacht de rechter met een omgangsregeling, maar niet met een geschil over de school**, en ook niet als de plicht van art. 1:247a niet geldt. -/
theorem art1_253a_lid3_alleenRegeling (p b : Bool) : art1_253a_aanhouden true true (.samenleving true) false false = true ∧ art1_253a_aanhouden false true (.samenleving true) p b = false ∧
    art1_253a_aanhouden true true (.samenleving false) p b = false ∧ art1_253a_aanhouden true true (.samenleving true) true b = false ∧ art1_253a_aanhouden true true (.samenleving true) false true = false := by
  cases p <;> cases b <;> decide

/-- Art. 1:253a lid 5: de rechtbank beproeft eerst een vergelijk tussen de ouders. Komt dat niet tot stand en verzet het belang van het kind zich niet, dan kan zij, ook ambtshalve, een dwangmiddel opleggen of tenuitvoerlegging met de sterke arm toestaan. -/
@[artikel "1:253a" 5]
def art1_253a_dwangmiddel (vergelijkBeproefd vergelijkBereikt belangKindVerzet : Bool) : Bool := vergelijkBeproefd && !vergelijkBereikt && !belangKindVerzet

/-- **Een dwangsom om de regeling kracht bij te zetten kan pas als de rechtbank een vergelijk heeft beproefd en dat is mislukt, en nooit tegen het belang van het kind.** -/
@[artikel "1:253a" 5]
theorem art1_253a_lid5_eerstVergelijk (b k v : Bool) : art1_253a_dwangmiddel b k v = true ↔ b = true ∧ k = false ∧ v = false := by cases b <;> cases k <;> cases v <;> decide

/-- Art. 1:253a lid 6: de rechtbank behandelt het verzoek binnen zes weken. -/
@[artikel "1:253a" 6]
def art1_253a_behandelenVoor (verzoek : Dag) : Dag := verzoek + weken 6

/-- Een verzoek van 1 maart 2026 moet uiterlijk op 12 april worden behandeld. -/
theorem art1_253a_lid6_zesWeken : art1_253a_behandelenVoor (Datum.nr ⟨2026, 3, 1⟩) = Datum.nr ⟨2026, 4, 12⟩ := by decide +kernel

vereist WetboekVanBurgerlijkeRechtsvordering art "812" voor art1_253a_dwangmiddel omdat "art. 1:253a lid 5: tenuitvoerlegging met de sterke arm"

/-! ## Meerderjarigverklaring (art. 1:253ha) -/

/-- Een verzoek van of voor een minderjarige moeder om haar meerderjarig te verklaren. -/
@[artikel "1:253ha" 1, artikel "1:253ha" 2, artikel "1:253ha" 3, artikel "1:253ha" 4]
structure Meerderjarigverklaring where
  vrouw : Bool := true
  geboren : Datum
  bevallen : Option Datum
  /-- Lid 2: ingediend door de raad; dan is haar schriftelijke, niet ingetrokken toestemming nodig. -/
  doorRaad : Bool := false
  toestemming : Bool := true
  wilZelfVerzorgen : Bool := true
  /-- Lid 4: in het belang van moeder en kind. -/
  wenselijk : Bool
  deriving DecidableEq, Repr

/-- Art. 1:253ha: voor een minderjarige vrouw vanaf zestien jaar. Het verzoek kan al voor de bevalling, de beslissing niet eerder dan na de bevalling en na haar zestiende verjaardag. -/
@[artikel "1:253ha" 1, artikel "1:253ha" 2, artikel "1:253ha" 3, artikel "1:253ha" 4]
def Meerderjarigverklaring.kanOp (m : Meerderjarigverklaring) (op : Datum) : Bool :=
  m.vrouw && m.wilZelfVerzorgen && (!m.doorRaad || m.toestemming) && m.geboren.leeftijdBereikt op 16 && art1_233_minderjarig m.geboren op && m.bevallen.any (fun b => decide (b.nr ≤ op.nr)) && m.wenselijk

/-- Lid 5: zij kan zelf procederen en in beroep gaan. -/
@[artikel "1:253ha" 5]
def art1_253ha_lid5_bekwaam (m : Meerderjarigverklaring) : Bool := m.vrouw

/-- **Een meisje van vijftien kan zelf procederen over haar meerderjarigverklaring**, ook als de rechter nog niet kan beslissen. -/
theorem art1_253ha_lid5_zelf : let m : Meerderjarigverklaring := { geboren := ⟨2009, 1, 1⟩, bevallen := none, wenselijk := true }
    art1_253ha_lid5_bekwaam m = true ∧ m.kanOp ⟨2024, 2, 9⟩ = false := by decide +kernel

/-- **Een meisje van zestien kan door een rechterlijke verklaring gezag krijgen, een jongen van zeventien nooit.** De tekst zegt "de minderjarige vrouw". Na de verklaring is zij niet meer minderjarig (art. 1:233), dus ook niet meer onbevoegd (art. 1:246). -/
theorem art1_253ha_alleenVrouw :
    ({ geboren := ⟨2008, 1, 1⟩, bevallen := some ⟨2024, 2, 1⟩, wenselijk := true } : Meerderjarigverklaring).kanOp ⟨2024, 2, 9⟩ = true ∧
      (∀ op, ({ vrouw := false, geboren := ⟨2006, 12, 1⟩, bevallen := some ⟨2024, 2, 1⟩, wenselijk := true } : Meerderjarigverklaring).kanOp op = false) ∧
      art1_246_onbevoegd ⟨2008, 1, 1⟩ ⟨2024, 2, 9⟩ = true ∧ art1_246_onbevoegd ⟨2008, 1, 1⟩ ⟨2024, 2, 9⟩ (meerderjarigVerklaard := true) = false := by
  refine ⟨by decide +kernel, fun op => by simp [Meerderjarigverklaring.kanOp], by decide +kernel, by decide +kernel⟩

/-- **Vanaf haar achttiende valt er niets meer te verklaren.** -/
theorem art1_253ha_lid1_minderjarig : let m : Meerderjarigverklaring := { geboren := ⟨2006, 2, 10⟩, bevallen := some ⟨2024, 1, 1⟩, wenselijk := true }
    m.kanOp ⟨2024, 2, 9⟩ = true ∧ m.kanOp ⟨2024, 2, 10⟩ = false ∧ ({ m with geboren := ⟨1990, 1, 1⟩ } : Meerderjarigverklaring).kanOp ⟨2024, 2, 9⟩ = false := by decide +kernel

/-- **De raad kan het verzoek alleen doen met toestemming van het meisje, en trekt zij die in, dan vervalt het.** Voor de bevalling kan de rechter nog niet beslissen, op de dag zelf wel. -/
@[artikel "1:253ha" 2, artikel "1:253ha" 3]
theorem art1_253ha_lid2_toestemming : let m : Meerderjarigverklaring := { geboren := ⟨2008, 1, 1⟩, bevallen := some ⟨2024, 2, 9⟩, wenselijk := true }
    m.kanOp ⟨2024, 2, 9⟩ = true ∧ m.kanOp ⟨2024, 2, 8⟩ = false ∧ ({ m with bevallen := none } : Meerderjarigverklaring).kanOp ⟨2024, 2, 9⟩ = false ∧
      ({ m with doorRaad := true } : Meerderjarigverklaring).kanOp ⟨2024, 2, 9⟩ = true ∧ ({ m with doorRaad := true, toestemming := false } : Meerderjarigverklaring).kanOp ⟨2024, 2, 9⟩ = false ∧
      ({ m with toestemming := false } : Meerderjarigverklaring).kanOp ⟨2024, 2, 9⟩ = true := by decide +kernel

/-- Art. 1:253ha lid 4, tweede zin: het gezin na de meerderjarigverklaring. Zij is niet meer minderjarig, en "indien een ander met het gezag is belast, wordt de moeder daarmee belast". `andersOnbevoegd`: zij is ook om een andere reden dan haar leeftijd
onbevoegd; dan kan zij het gezag niet krijgen (art. 1:246) en houdt wie het heeft het. -/
@[artikel "1:253ha" 4, artikel "1:246"]
def Gezin.naMeerderjarigverklaring (g : Gezin) (andersOnbevoegd : Bool := false) : Gezin :=
  { g with moederOnbevoegd := andersOnbevoegd, inAfwijking := if andersOnbevoegd then g.inAfwijking else if g.inAfwijking.isSome || g.relatie.dragers.contains .voogd then some [.moeder] else none }

/-- **Een meerderjarig verklaarde moeder krijgt het gezag ook als er al een voogd is; wie gewoon achttien wordt, niet.** Was er niemand met gezag, ook niet na een erkenning, dan krijgt zij het eveneens. -/
theorem art1_253ha_lid4_voogd :
    let g : Gezin := { relatie := .eenOuder false, moederOnbevoegd := true, inAfwijking := some [.voogd] }
    g.naMeerderjarigverklaring.gezag = [.moeder] ∧ ({ g with moederOnbevoegd := false } : Gezin).gezag = [.voogd] ∧
      ({ relatie := .ongehuwd (some { gezag := .moederSindsBevallingOnbevoegd .loopt }) false, moederOnbevoegd := true } : Gezin).naMeerderjarigverklaring.gezag = [.moeder] ∧
      ({ relatie := .ongehuwd (some { gezag := .moederSindsBevallingOnbevoegd .geen }) false, moederOnbevoegd := true } : Gezin).naMeerderjarigverklaring.gezag = [.moeder] := by decide

/-- **Staat het meisje ook onder curatele, dan verandert de verklaring niets aan het gezag**: een voogd blijft voogd. -/
theorem art1_253ha_lid4_onbevoegd (g : Gezin) (h : g.moederOnbevoegd = true) : g.naMeerderjarigverklaring true = g ∧
    (({ relatie := .eenOuder false, moederOnbevoegd := true, inAfwijking := some [.voogd] } : Gezin).naMeerderjarigverklaring true).gezag = [.voogd] := by
  refine ⟨?_, by decide⟩
  obtain ⟨r, m, a, i, v⟩ := g
  simp only at h; subst h; rfl

/-! ## Het bewind van de ouders (art. 1:253i–1:253m) -/

/-- Hoe het bewind over het vermogen van het kind is geregeld. -/
@[artikel "1:253i" 4]
inductive Bewindsafwijking where
  | geen
  /-- Onder a: de rechter gaf het gezag aan één ouder en het bewind aan de ander, op verzoek en zonder verzet. -/
  | ouderZonderGezag
  /-- Onder b: art. 1:276 lid 2, goederen van kinderen onder verschillend gezag. -/
  | gemeenschappelijkeGoederen
  /-- Onder c: de schenker of erflater wees een ander aan voor deze goederen. -/
  | schenkerOfErflater
  deriving DecidableEq, Repr

/-- Art. 1:253i lid 4 onder a: kan de rechter het bewind aan de ouder zonder gezag geven? Alleen "bij de beschikking" die het gezag aan een van de ouders opdraagt, op eensluidend verzoek, of op verzoek van één als de ander zich niet verzet. -/
@[artikel "1:253i" 4]
def art1_253i_bewindBijAnderKan (bijBeslissingOverGezag eensluidendVerzoek verzoekVanEen anderVerzet : Bool) : Bool :=
  bijBeslissingOverGezag && (eensluidendVerzoek || (verzoekVanEen && !anderVerzet))

/-- **Tegen de wil van een van de ouders kan de rechter gezag en bewind niet splitsen**, en uit zichzelf ook niet. -/
theorem art1_253i_lid4_verzet (b : Bool) : art1_253i_bewindBijAnderKan b false true true = false ∧ art1_253i_bewindBijAnderKan b false false false = false ∧ art1_253i_bewindBijAnderKan true false true false = true ∧
    art1_253i_bewindBijAnderKan true true false false = true ∧ art1_253i_bewindBijAnderKan false true true false = false := by cases b <;> decide

/-- Art. 1:253i lid 4: raakt de afwijking dit onderdeel van het gezag? Alleen het bewind kan bij een ander liggen: onder a over het hele vermogen, onder b en c alleen over "die goederen" (`aangewezenGoed`). -/
@[artikel "1:253i" 4, artikel "1:245" 4]
def Bewindsafwijking.raakt (a : Bewindsafwijking) (o : Gezagsonderdeel) (aangewezenGoed : Bool) : Bool := o == .bewindOverVermogen && match a with
  | .geen => false
  | .ouderZonderGezag => true
  | .gemeenschappelijkeGoederen | .schenkerOfErflater => aangewezenGoed

/-- Waarvoor een ouder namens het kind wil handelen. -/
@[artikel "1:253i" 1]
inductive Kindhandeling where
  /-- Bewind over een goed van het kind; `aangewezenGoed`: het hoort tot de goederen waarvoor art. 1:276 lid 2, een schenker of een erflater een andere bewindvoerder gaf. -/
  | bewind (aangewezenGoed : Bool)
  /-- Vertegenwoordiging "in burgerlijke handelingen" die geen bewind over het vermogen zijn. -/
  | vertegenwoordiging
  deriving DecidableEq, Repr

/-- Art. 1:253i lid 4: raakt de afwijking deze handeling? -/
@[artikel "1:253i" 4]
def Kindhandeling.geraaktDoor (h : Kindhandeling) (a : Bewindsafwijking) : Bool := match h with
  | .bewind aangewezenGoed => a.raakt .bewindOverVermogen aangewezenGoed
  | .vertegenwoordiging => a.raakt .vertegenwoordiging false

/-- Art. 1:253i lid 1, 3 en 4: mag deze ouder alleen het bewind voeren over dit goed, of het kind alleen vertegenwoordigen? In de regel moet hij het gezag hebben. Oefent hij het samen uit, dan mag hij alleen handelen "mits niet van bezwaren van de andere
ouder is gebleken"; een geschil gaat naar de kantonrechter (`Gezagsgeschil.rechter`). Raakt een afwijking van lid 4 de handeling, dan voert alleen wie is aangewezen het
bewind. `aangewezen`: dat is deze ouder. Onder a heeft de rechter bij de beschikking over het gezag bepaald dat "de ouder die niet het gezag over het kind zal uitoefenen" het bewind voert; onder b wijst de rechtbank "een van dezen of een derde" aan (art.
1:276 lid 2), onder c de schenker of erflater "een ander". -/
@[artikel "1:253i" 1, artikel "1:253i" 3, artikel "1:253i" 4, artikel "1:276" 2]
def art1_253i_magAlleen (heeftGezag samenMetAnder bezwaarAnder : Bool) (afwijking : Bewindsafwijking) (h : Kindhandeling) (aangewezen : Bool) : Bool :=
  if h.geraaktDoor afwijking then aangewezen else heeftGezag && !(samenMetAnder && bezwaarAnder)

/-- **Erft een kind een schilderij onder bewind van een oom, dan mag zijn moeder nog gewoon een spaarrekening voor hem openen.** Alleen over het schilderij gaat de oom. Een ouder zonder gezag mag niets van dit alles, tenzij hij
is aangewezen (`art1_253i_lid4_wieWel`). -/
theorem art1_253i_schilderij (s b g : Bool) (a : Bewindsafwijking) (h : Kindhandeling) :
    art1_253i_magAlleen true false b .schenkerOfErflater (.bewind false) false = true ∧ art1_253i_magAlleen true false b .schenkerOfErflater (.bewind true) false = false ∧
    art1_253i_magAlleen true false b a .vertegenwoordiging false = true ∧ art1_253i_magAlleen false s b a h false = false ∧ art1_253i_magAlleen true true true a h false = false ∧
    art1_253i_magAlleen true true false .geen (.bewind g) false = true := by
  cases a <;> cases h <;> simp [art1_253i_magAlleen, Kindhandeling.geraaktDoor, Bewindsafwijking.raakt]

/-- **Kreeg de moeder het gezag en de vader het bewind, dan beheert hij het spaargeld en zij niet, ook niet als zij daarna het gezag verliest.** Het bewind volgt de aanwijzing en niet het gezag van nu; vertegenwoordigen doet alleen wie gezag heeft. -/
@[artikel "1:253i" 4]
theorem art1_253i_lid4_wieWel (gezag s b g w : Bool) : art1_253i_magAlleen gezag s b .ouderZonderGezag (.bewind g) true = true ∧ art1_253i_magAlleen gezag s b .ouderZonderGezag (.bewind g) false = false ∧
    art1_253i_magAlleen false s b .ouderZonderGezag .vertegenwoordiging w = false ∧ art1_253i_magAlleen true false b .ouderZonderGezag .vertegenwoordiging w = true := by
  simp [art1_253i_magAlleen, Kindhandeling.geraaktDoor, Bewindsafwijking.raakt]

/-- **Ook een ouder zonder gezag kan worden aangewezen voor wat een kind erft of met een halfbroer deelt**, maar alleen voor die goederen; de rest beheert wie het gezag heeft. -/
@[artikel "1:253i" 4, artikel "1:276" 2]
theorem art1_253i_lid4_dieGoederen (gezag s b w : Bool) (a : Bewindsafwijking) (h : a = .gemeenschappelijkeGoederen ∨ a = .schenkerOfErflater) :
    art1_253i_magAlleen gezag s b a (.bewind true) w = w ∧ art1_253i_magAlleen false s b a (.bewind false) w = false ∧ art1_253i_magAlleen true false b a (.bewind false) w = true := by
  rcases h with rfl | rfl <;> simp [art1_253i_magAlleen, Kindhandeling.geraaktDoor, Bewindsafwijking.raakt]

/-- **De zorg voor de persoon van het kind en zijn vertegenwoordiging blijven bij wie het gezag heeft**, wie ook het bewind voert. -/
theorem art1_253i_lid4_alleenBewind (a : Bewindsafwijking) (o : Gezagsonderdeel) (g : Bool) (h : a.raakt o g = true) : o = .bewindOverVermogen := by
  cases o <;> simp_all [Bewindsafwijking.raakt]

/-- Art. 1:253i lid 6: vervalt het door de schenker of erflater ingestelde bewind, dan gelden lid 1 tot en met 3 weer. -/
@[artikel "1:253i" 6]
def Bewindsafwijking.naVervallen : Bewindsafwijking → Bewindsafwijking
  | .schenkerOfErflater => .geen
  | a => a

/-- **Eindigt het bewind van de oom, dan voert de ouder met gezag vanzelf het bewind**; de rechter hoeft hem niet aan te wijzen. -/
theorem art1_253i_lid6_vervallen (g : Bool) : art1_253i_magAlleen true false false Bewindsafwijking.schenkerOfErflater.naVervallen (.bewind g) false = true ∧
    Bewindsafwijking.ouderZonderGezag.naVervallen = .ouderZonderGezag := by cases g <;> decide

/-- Lid 5: bij een schenkings- of testamentair bewind kunnen de ouders met gezag rekening en verantwoording vragen. -/
@[artikel "1:253i" 5]
def art1_253i_rekeningVragen (afwijking : Bewindsafwijking) (heeftGezag : Bool) : Bool := afwijking == .schenkerOfErflater && heeftGezag

/-- **Alleen een ouder met gezag kan de oom vragen wat hij met de erfenis doet**; bij de andere afwijkingen geeft lid 5 dat recht niet. -/
theorem art1_253i_lid5_wie (g : Bool) : art1_253i_rekeningVragen .schenkerOfErflater g = g ∧ art1_253i_rekeningVragen .ouderZonderGezag g = false ∧ art1_253i_rekeningVragen .gemeenschappelijkeGoederen g = false := by
  cases g <;> decide

/-- Art. 1:253j: aansprakelijk voor schade door slecht bewind, niet voor de vruchten waarvan de ouder zelf het genot heeft. -/
@[artikel "1:253j"]
def art1_253j_schade (slechtBewind : Bool) (schade waarvanVruchten : Nat) (heeftVruchtgenot : Bool) : Nat :=
  if slechtBewind then schade - (if heeftVruchtgenot then waarvanVruchten else 0) else 0

/-- **Een ouder hoeft het kind de gemiste rente niet te vergoeden die hij zelf had mogen houden**; zonder vruchtgenot wel. Bij goed bewind is hij niets verschuldigd. -/
theorem art1_253j_rente : art1_253j_schade true 1000 200 true = 800 ∧ art1_253j_schade true 1000 200 false = 1000 ∧ ∀ s v g, art1_253j_schade false s v g = 0 := ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- Art. 1:253k: de voogdijregels die ook voor het bewind van ouders gelden: art. 1:342 lid 2, 1:344–1:357 en 1:370. Zij staan in `VoogdijBewind.lean`. -/
@[artikel "1:253k"]
def art1_253k_vanToepassing (artikelnummer : Nat) (lid : Nat := 0) : Bool :=
  (artikelnummer == 342 && lid == 2) || decide (344 ≤ artikelnummer && artikelnummer ≤ 357) || artikelnummer == 370

/-- **Niet alle regels over het bewind van de voogd gelden voor ouders**: art. 1:342 lid 1, 1:343 en 1:358 niet. -/
theorem art1_253k_grenzen : art1_253k_vanToepassing 342 2 = true ∧ art1_253k_vanToepassing 342 1 = false ∧ art1_253k_vanToepassing 343 = false ∧ art1_253k_vanToepassing 344 = true ∧
    art1_253k_vanToepassing 357 = true ∧ art1_253k_vanToepassing 358 = false ∧ art1_253k_vanToepassing 370 = true := by decide

/-- Art. 1:253l lid 1 en 2: voor welke ouder lid 1 geldt: "elke ouder die het gezag over zijn kind uitoefent", en overeenkomstig de ouder wiens gezag "is beëindigd, tenzij de andere ouder het gezag uitoefent". -/
@[artikel "1:253l" 1, artikel "1:253l" 2]
def art1_253l_geldtVoor (heeftGezag gezagBeeindigd andereOuderHeeftGezag : Bool) : Bool := heeftGezag || (gezagBeeindigd && !andereOuderHeeftGezag)

/-- Art. 1:253l lid 1 en 2 en 1:253m: het vruchtgenot van het vermogen van het kind; niet als schenker of erflater het uitsloot. -/
@[artikel "1:253l" 1, artikel "1:253l" 2, artikel "1:253m"]
def art1_253l_vruchtgenot (heeftGezag gezagBeeindigd andereOuderHeeftGezag uitgesloten : Bool) : Bool :=
  !uitgesloten && art1_253l_geldtVoor heeftGezag gezagBeeindigd andereOuderHeeftGezag

/-- **Wie het gezag door de rechter verliest, houdt de rente op het spaargeld van zijn kind als er een voogd komt; wie het na een scheiding verliest niet.** Lid 2 spreekt van gezag dat "is beëindigd". -/
theorem art1_253l_naBeeindiging : art1_253l_vruchtgenot false true false false = true ∧ art1_253l_vruchtgenot false true true false = false ∧
    art1_253l_vruchtgenot false false true false = false := by decide

/-- Lid 1, tweede zin, en lid 2: het kind dat bij de ouder inwoont en anders dan incidenteel inkomen uit arbeid heeft, draagt naar draagkracht bij aan het huishouden. `ouderOnderLid1`: `art1_253l_geldtVoor`. -/
@[artikel "1:253l" 1, artikel "1:253l" 2]
def art1_253l_kindDraagtBij (ouderOnderLid1 inwonend inkomenUitArbeid incidenteel : Bool) : Bool := ouderOnderLid1 && inwonend && inkomenUitArbeid && !incidenteel

/-- **Ook bij een ouder wiens gezag is beëindigd, betaalt een inwonend kind met een baan mee, tenzij de andere ouder het gezag heeft.** Een vakantiebaantje telt niet. -/
theorem art1_253l_lid2_bijdrage (a : Bool) : art1_253l_kindDraagtBij (art1_253l_geldtVoor false true a) true true false = !a ∧ art1_253l_kindDraagtBij (art1_253l_geldtVoor true false a) true true false = true ∧
    art1_253l_kindDraagtBij (art1_253l_geldtVoor true false a) true true true = false := by cases a <;> decide

/-- Lid 3: aan het vruchtgenot zijn de lasten verbonden die op een vruchtgebruiker rusten (art. 3:220): de ouder betaalt het gewone onderhoud, niet de grote reparatie. -/
@[artikel "1:253l" 3]
def art1_253l_lid3_voorOuder (l : Last) : Bool := l.voorVruchtgebruiker

/-- **Wie de huur van het huis van zijn kind mag houden, betaalt het schilderwerk, maar niet een nieuwe fundering.** -/
theorem art1_253l_lid3_onderhoud : art1_253l_lid3_voorOuder .gewoneLastOfHerstelling = true ∧ art1_253l_lid3_voorOuder .buitengewoneHerstelling = false := ⟨rfl, rfl⟩

/-! ## Onbevoegdheid, onmogelijkheid en verblijf bij anderen (art. 1:253q–1:253s) -/

/-- Wat er gebeurt als een gezagsdrager uitvalt. -/
@[artikel "1:253q" 1, artikel "1:253q" 2, artikel "1:253q" 3, artikel "1:253r" 1]
inductive Uitval where
  | anderAlleen
  /-- De rechtbank geeft het gezag aan de andere ouder. -/
  | andereOuderDoorRechter
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:253q lid 1–3: bij gezamenlijk gezag gaat de ander alleen door; vallen beiden uit, dan komt er een voogd; valt een alleenstaande gezagsdrager uit, dan gaat de andere ouder voor, tenzij het belang van het kind zich verzet.
`andereOuderEr`: er is een andere ouder die zelf bevoegd is. Art. 1:253r lid 1: hetzelfde bij (tijdelijke) onmogelijkheid of een onbekende verblijfplaats. -/
@[artikel "1:253q" 1, artikel "1:253q" 2, artikel "1:253q" 3, artikel "1:253r" 1]
def art1_253q_gevolg (gezamenlijk beideVallenUit andereOuderEr : Bool) (b : Belangenweging) : Uitval :=
  if gezamenlijk then (if beideVallenUit then .voogd else .anderAlleen)
  else if andereOuderEr && Gezagsverzoek.bijOnbevoegdheidAnder.toets.toewijzen b then .andereOuderDoorRechter else .voogd

/-- **Komt een alleenstaande moeder onder curatele, dan krijgt de vader het gezag, tenzij het belang van het kind zich daartegen verzet of hij er niet is; dan komt er een voogd.** Deelden zij het gezag, dan gaat hij alleen door en weegt de rechter niets. -/
@[artikel "1:253q" 1, artikel "1:253q" 2, artikel "1:253q" 3]
theorem art1_253q_lid3_anderGaatVoor (b : Belangenweging) (e : Bool) : (art1_253q_gevolg false false true b = .andereOuderDoorRechter ↔ b.verzet = false) ∧ (b.verzet = true → art1_253q_gevolg false false true b = .voogd) ∧
    art1_253q_gevolg false false false b = .voogd ∧ art1_253q_gevolg true false e b = .anderAlleen ∧ art1_253q_gevolg true true e b = .voogd := by
  cases h : b.verzet <;> simp [art1_253q_gevolg, Gezagsverzoek.toets, Gezagstoets.toewijzen, h]

/-- Art. 1:253q lid 4 en 1:253v lid 5: wie de rechtbank vraagt om in het gezag te voorzien; zij kan het ook ambtshalve. -/
@[artikel "1:253q" 4, artikel "1:253v" 5]
inductive UitvalVerzoeker where
  | ouder
  | bloedOfAanverwant
  | raad
  | gecertificeerdeInstelling
  | aanvaardeRechtspersoon
  | ambtshalve
  /-- De ander dan de ouder die samen met de uitgevallen ouder het gezag had. -/
  | anderMetGezag
  | overig
  deriving DecidableEq, Repr

/-- Art. 1:253q lid 4 en 1:253v lid 5, laatste zin: kan de rechtbank op dit initiatief beslissen? Hadden een ouder en een ander samen het gezag en zijn beiden onbevoegd, dan kan het verzoek "tevens door de ander dan de ouder worden gedaan". -/
@[artikel "1:253q" 4, artikel "1:253v" 5]
def UitvalVerzoeker.kan (v : UitvalVerzoeker) (gezagVanOuderEnAnder : Bool) : Bool := match v with
  | .anderMetGezag => gezagVanOuderEnAnder
  | .overig => false
  | _ => true

/-- **Een buurman kan de rechtbank niet om een voogd vragen; een stiefouder die het gezag deelde wel.** -/
theorem art1_253q_lid4_wie (g : Bool) : UitvalVerzoeker.overig.kan g = false ∧ UitvalVerzoeker.anderMetGezag.kan true = true ∧ UitvalVerzoeker.anderMetGezag.kan false = false ∧ UitvalVerzoeker.bloedOfAanverwant.kan g = true := by
  cases g <;> decide

/-- Art. 1:253q lid 1 en 5 en 1:253r lid 2: hoe het gezag terugkomt. -/
@[artikel "1:253q" 1, artikel "1:253q" 5, artikel "1:253r" 2]
inductive Gezagsherstel where
  | vanRechtswege
  /-- Op verzoek, tenzij het belang van het kind zich verzet. -/
  | verzoekTenzijVerzet
  /-- Alleen als aan art. 1:277 lid 1 is voldaan, zoals na een beëindiging. -/
  | verzoekMetToetsVan277
  deriving DecidableEq, Repr

/-- Hoe het gezag terugkomt als de grond van de uitval is vervallen. `anderNamGezagWaar`: het gezag was gezamenlijk en de ander oefende het in de tussentijd alleen uit. Art. 1:253q lid 5 noemt alleen "de ouder die het gezag alleen uitoefende"; gekozen lezing:
waren twee gezamenlijke gezagsdragers allebei onbevoegd, dan geldt dezelfde weg. -/
@[artikel "1:253q" 1, artikel "1:253q" 5, artikel "1:253r" 2]
def herstelNaUitval (onmogelijkheidOfVermissing anderNamGezagWaar : Bool) : Gezagsherstel :=
  if anderNamGezagWaar then .vanRechtswege else if onmogelijkheidOfVermissing then .verzoekMetToetsVan277 else .verzoekTenzijVerzet

/-- **Wie buiten zijn schuld het gezag niet kon uitoefenen, krijgt het moeilijker terug dan wie onbevoegd was.** Een alleenstaande ouder die lang in coma lag (art. 1:253r) moet aan dezelfde eisen voldoen als een ouder wiens gezag is beëindigd; na
curatele (art. 1:253q) volstaat dat het belang van het kind zich niet verzet. -/
theorem art1_253r_strenger : herstelNaUitval true false = .verzoekMetToetsVan277 ∧ herstelNaUitval false false = .verzoekTenzijVerzet := ⟨rfl, rfl⟩

/-- **Lagen beide ouders in coma en herstellen zij, dan heeft niemand het gezag tot de rechter beslist**, ook niet als het een moeder en haar partner waren (art. 1:253sa lid 2). Viel een van twee uit, dan herleeft hun gezamenlijk gezag wel. Belast de rechter alleen de
vader weer, dan heeft hij het alleen. -/
@[artikel "1:253r" 2, artikel "1:253sa" 2]
theorem art1_253r_lid2_beidenUitgevallen (o a m : Bool) :
    ({ relatie := .gehuwdOfPartners, moederOnbevoegd := o, anderOnbevoegd := a, gezagVerloren := [.moeder, .andereOuder] } : Gezin).gezag = [] ∧
      ({ relatie := .eenOuder true, moederOnbevoegd := o, anderOnbevoegd := a, gezagVerloren := [.moeder, .partnerNietOuder] } : Gezin).gezag = [] ∧ herstelNaUitval m false ≠ .vanRechtswege ∧
      ({ relatie := .eenOuder true } : Gezin).gezag = [.moeder, .partnerNietOuder] ∧ herstelNaUitval m true = .vanRechtswege ∧
      ({ relatie := .gehuwdOfPartners, gezagVerloren := [.moeder] } : Gezin).gezag = [.andereOuder] := by cases o <;> cases a <;> cases m <;> decide

/-- Een verzoek na het vervallen van de onbevoegdheid. -/
@[artikel "1:253q" 5]
inductive Herstelverzoek where
  /-- Eerste zin: de ouder die het gezag alleen uitoefende, vraagt het terug. -/
  | alleen (doorDezeOuder : Bool)
  /-- Tweede zin: "op verzoek van de ouders of een van hen" gezamenlijk gezag. -/
  | gezamenlijk (doorOuder : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:253q lid 5: kan de rechtbank dit toewijzen? Vraagt de ouder het gezag zelf terug, dan krijgt hij het tenzij het belang van het kind zich verzet. Gezamenlijk gezag "kan" zij geven; een maatstaf staat er niet bij.
`grondVervallen`: wie het gezag krijgt, is bevoegd; bij gezamenlijk gezag dus ook de andere ouder (art. 1:246). -/
@[artikel "1:253q" 5]
def Herstelverzoek.kan (v : Herstelverzoek) (grondVervallen : Bool) (b : Belangenweging) : Bool := grondVervallen && match v with
  | .alleen doorDezeOuder => doorDezeOuder && Gezagsverzoek.weerBevoegd.toewijzen true b
  | .gezamenlijk doorOuder => doorOuder

/-- **Is de curatele van een ouder opgeheven, dan kan ook de andere ouder vragen om voortaan samen het gezag te hebben**, maar niet namens hem om eenhoofdig gezag. Zolang de curatele loopt, kan niets van dit alles. -/
theorem art1_253q_lid5_gezamenlijk (b : Belangenweging) (v : Herstelverzoek) : (Herstelverzoek.gezamenlijk true).kan true b = true ∧ (Herstelverzoek.gezamenlijk false).kan true b = false ∧
    (Herstelverzoek.alleen true).kan true b = !b.verzet ∧ (Herstelverzoek.alleen false).kan true b = false ∧ v.kan false b = false := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩; simp [Herstelverzoek.kan, Gezagsverzoek.toewijzen, Gezagsverzoek.toets, Gezagstoets.toewijzen]

/-- De termijn van een jaar verzorging in het gezin die pleegouders rechten geeft (art. 1:253s, 1:265i, 1:267, 1:275, 1:299a en 1:336a). -/
@[artikel "1:253s" 1, artikel "1:265i" 1, artikel "1:267" 1, artikel "1:299a" 1, artikel "1:336a" 1]
def pleegjaar (sinds op : Datum) : Bool := sinds.leeftijdBereikt op 1

/-- Art. 1:253s lid 1 en 2: na een jaar mogen de ouders het kind alleen weghalen met toestemming van de verzorgers of van de rechtbank. Wanneer de rechtbank die weigert (lid 2, tweede zin), zegt
`Weghaler.toestemming` in `Voogdij.lean`. -/
@[artikel "1:253s" 1, artikel "1:253s" 2]
def art1_253s_magWeghalen (metInstemmingGeplaatst : Bool) (sinds op : Datum) (toestemmingVerzorgers toestemmingRechtbank : Bool) : Bool :=
  !(metInstemmingGeplaatst && pleegjaar sinds op) || toestemmingVerzorgers || toestemmingRechtbank

/-- **Een dag voor het jaar om is, halen ouders hun kind nog zelf op; daarna niet meer zonder toestemming.** Was het kind er zonder hun instemming, dan geldt het artikel niet. -/
theorem art1_253s_eenJaar : let sinds : Datum := ⟨2023, 2, 9⟩
    art1_253s_magWeghalen true sinds ⟨2024, 2, 8⟩ false false = true ∧ art1_253s_magWeghalen true sinds ⟨2024, 2, 9⟩ false false = false ∧ art1_253s_magWeghalen true sinds ⟨2024, 2, 9⟩ false true = true ∧
      art1_253s_magWeghalen true sinds ⟨2024, 2, 9⟩ true false = true ∧ art1_253s_magWeghalen false sinds ⟨2024, 2, 9⟩ false false = true := by decide +kernel

/-- Een verzoek om ondertoezichtstelling of beëindiging van het gezag. -/
@[artikel "1:253s" 3]
structure Maatregelverzoek where
  aanhangig : Dag
  /-- De dag waarop er bij gewijsde op is beslist; `none`: nog niet. -/
  gewijsde : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:253s lid 3: de laatste dag waarop de afwijzing geldt; `none`: het einde staat nog niet vast. De rechtbank bepaalt een termijn van hoogstens zes maanden. Is voor het einde daarvan een ondertoezichtstelling of beëindiging van het gezag verzocht, dan
"blijft" de beschikking gelden tot op dat verzoek bij gewijsde is beslist. Gekozen lezing: een gewijsde binnen de termijn verkort haar niet. -/
@[artikel "1:253s" 3]
def art1_253s_afwijzingTot (beschikking termijn : Dag) (maatregel : Option Maatregelverzoek) : Option Dag :=
  let einde := min termijn (Kalender.maandenLater beschikking 6)
  match maatregel with
  | some m => if m.aanhangig ≤ einde then m.gewijsde.map (max einde) else some einde
  | none => some einde

/-- **Een verzoek om ondertoezichtstelling houdt de afwijzing alleen in stand als het voor het einde van de termijn is gedaan.** Dan blijft zij gelden zolang er niet onherroepelijk is beslist; een verzoek daarna brengt haar niet terug. -/
theorem art1_253s_lid3_opTijd (b t a : Dag) (g : Option Dag) (h : min t (Kalender.maandenLater b 6) < a) :
    art1_253s_afwijzingTot b t (some ⟨a, g⟩) = art1_253s_afwijzingTot b t none ∧ (∀ v, v ≤ min t (Kalender.maandenLater b 6) → art1_253s_afwijzingTot b t (some ⟨v, none⟩) = none) := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [art1_253s_afwijzingTot, Nat.not_le.mpr h, ite_false]
  · simp only [art1_253s_afwijzingTot, hv, ite_true, Option.map_none]

/-- **Zonder zo'n verzoek geldt de afwijzing nooit langer dan zes maanden, en een snelle beslissing maakt haar niet korter dan de termijn.** -/
theorem art1_253s_lid3_zesMaanden (b t a g e : Dag) : (art1_253s_afwijzingTot b t none = some e → e ≤ Kalender.maandenLater b 6) ∧
    (art1_253s_afwijzingTot b t (some ⟨a, some g⟩) = some e → min t (Kalender.maandenLater b 6) ≤ e) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [art1_253s_afwijzingTot, Option.some.injEq] at h; subst h; exact Nat.min_le_right _ _
  · simp only [art1_253s_afwijzingTot] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq] at h; subst h; exact Nat.le_max_left _ _
    · simp only [Option.some.injEq] at h; subst h; exact Nat.le_refl _

/-! ## Gezag met een ander dan een ouder (art. 1:253t–1:253y) -/

/-- Een verzoek van een ouder en zijn partner of een ander om samen gezag te krijgen. -/
@[artikel "1:253t" 1, artikel "1:253t" 2, artikel "1:253t" 3, artikel "1:253t" 4]
structure GezagMetAnder where
  verzoek : Datum
  ouderHeeftGezagAlleen : Bool := true
  nauweBetrekking : Bool := true
  /-- Het kind heeft ook een andere (juridische) ouder. -/
  andereOuder : Bool
  samenZorgSinds : Option Datum := none
  alleenGezagSinds : Option Datum := none
  /-- Lid 4: een van de gevallen van art. 1:253q lid 1 of 1:253r. -/
  uitval : Bool := false
  rechtspersoon : Bool := false
  weging : Belangenweging
  deriving DecidableEq, Repr

/-- Art. 1:253t lid 1–4. Is er een andere ouder, dan een jaar samen gezorgd en drie jaar alleen gezag. -/
@[artikel "1:253t" 1, artikel "1:253t" 2, artikel "1:253t" 3, artikel "1:253t" 4]
def GezagMetAnder.toewijsbaar (g : GezagMetAnder) : Bool :=
  g.ouderHeeftGezagAlleen && g.nauweBetrekking && !g.uitval && !g.rechtspersoon &&
    (!g.andereOuder || (g.samenZorgSinds.any (·.leeftijdBereikt g.verzoek 1) && g.alleenGezagSinds.any (·.leeftijdBereikt g.verzoek 3))) &&
    Gezagsverzoek.metEenAnder.toets.toewijzen g.weging

/-- **Een kind kan nooit drie gezagsdragers hebben.** Delen de ouders het gezag, dan kan een stiefouder er niet bij, hoe lang hij ook meezorgt. -/
theorem art1_253t_nietDrie (g : GezagMetAnder) (h : g.ouderHeeftGezagAlleen = false) : g.toewijsbaar = false := by simp [GezagMetAnder.toewijsbaar, h]

/-- **Is er een andere ouder, dan moet de moeder drie jaar alleen het gezag hebben gehad en een jaar met haar partner voor het kind hebben gezorgd; is die er niet, dan geldt geen termijn.** Beide termijnen zijn nodig, tellen op de dag van het verzoek, en zijn
op de verjaardag vol. Een rechtspersoon kan nooit, en bij onbevoegdheid of onmogelijkheid ook niet. -/
@[artikel "1:253t" 2, artikel "1:253t" 4]
theorem art1_253t_lid2_termijnen : let g (zorg gezag : Option Datum) : GezagMetAnder :=
      { verzoek := ⟨2026, 3, 1⟩, andereOuder := true, samenZorgSinds := zorg, alleenGezagSinds := gezag, weging := ⟨true, false, false, false, false⟩ }
    (g (some ⟨2025, 3, 1⟩) (some ⟨2023, 3, 1⟩)).toewijsbaar = true ∧ (g (some ⟨2025, 3, 2⟩) (some ⟨2023, 3, 1⟩)).toewijsbaar = false ∧ (g (some ⟨2025, 3, 1⟩) (some ⟨2023, 3, 2⟩)).toewijsbaar = false ∧
      (g none (some ⟨2023, 3, 1⟩)).toewijsbaar = false ∧ (g (some ⟨2025, 3, 1⟩) none).toewijsbaar = false ∧ ({ g none none with andereOuder := false } : GezagMetAnder).toewijsbaar = true ∧
      ({ g none none with andereOuder := false, rechtspersoon := true } : GezagMetAnder).toewijsbaar = false ∧ ({ g none none with andereOuder := false, uitval := true } : GezagMetAnder).toewijsbaar = false := by
  decide +kernel

/-- Art. 1:253t lid 5 en 1:282 lid 7: naamswijziging tegelijk met gezamenlijk gezag of gezamenlijke voogdij: niet als een kind van twaalf of ouder niet instemde, het hoofdverzoek faalt of het belang van het kind zich verzet. -/
@[artikel "1:253t" 5, artikel "1:282" 7]
def naamswijzigingBijGezag (leeftijdKind : Nat) (kindStemdeIn hoofdverzoekToegewezen belangVerzet : Bool) : Bool :=
  hoofdverzoekToegewezen && !belangVerzet && (decide (leeftijdKind < 12) || kindStemdeIn)

/-- Art. 1:253v lid 1–3, 5 en 6: wat voor het gezamenlijk gezag van de ouder en de ander overeenkomstig geldt. Art. 1:253i niet als de ouder "het bewind niet voert ingevolge artikel 253i, vierde lid, onder a of c" (lid 2). Gekozen lezing:
bij onder c alleen niet voor de goederen die een ander beheert (`aangewezenGoed`), want over de rest voert de ouder het bewind wel. Bij onder a
vervalt het artikel naar de letter helemaal, ook wat het over de vertegenwoordiging zegt. De afdelingen 4 en 5 (lid 6) zijn die
over ondertoezichtstelling en beëindiging van het gezag. -/
@[artikel "1:253v" 1, artikel "1:253v" 2, artikel "1:253v" 3, artikel "1:253v" 5, artikel "1:253v" 6]
def art1_253v_vanToepassing (bewind : Bewindsafwijking) (aangewezenGoed : Bool := true) : List String :=
  ["1:246", "1:247", "1:249", "1:250", "1:253a", "1:253j", "1:253k", "1:253l", "1:253m", "1:253n", "1:253q lid 1", "1:253q lid 2", "1:253r", "1:253s", "titel 14, afdeling 4", "titel 14, afdeling 5"] ++
    (if bewind != .gemeenschappelijkeGoederen && bewind.raakt .bewindOverVermogen aangewezenGoed then [] else ["1:253i"])

/-- **Voert de andere ouder het bewind, dan krijgt een nieuwe partner dat er met het gezag niet bij.** Ondertoezichtstelling en beëindiging van het gezag gelden ook voor het gezag van de partner. -/
theorem art1_253v_lid2_bewind (b : Bewindsafwijking) : (art1_253v_vanToepassing .ouderZonderGezag).contains "1:253i" = false ∧ (art1_253v_vanToepassing .schenkerOfErflater).contains "1:253i" = false ∧
    (art1_253v_vanToepassing .geen).contains "1:253i" = true ∧ (art1_253v_vanToepassing .gemeenschappelijkeGoederen).contains "1:253i" = true ∧
    (art1_253v_vanToepassing b).contains "titel 14, afdeling 4" = true ∧ (art1_253v_vanToepassing b).contains "titel 14, afdeling 5" = true ∧ (art1_253v_vanToepassing b).contains "1:248" = false := by
  cases b <;> decide

/-- **Erft een kind een schilderij onder bewind van een oom, dan voeren de moeder en haar partner nog wel samen het bewind over het spaargeld.** Gaf de rechter het hele bewind aan de vader, dan geldt art. 1:253i voor geen enkel goed. -/
@[artikel "1:253v" 2]
theorem art1_253v_lid2_perGoed (g : Bool) : (art1_253v_vanToepassing .schenkerOfErflater false).contains "1:253i" = true ∧ (art1_253v_vanToepassing .schenkerOfErflater true).contains "1:253i" = false ∧
    (art1_253v_vanToepassing .ouderZonderGezag g).contains "1:253i" = false ∧ (art1_253v_vanToepassing .gemeenschappelijkeGoederen g).contains "1:253i" = true := by cases g <;> decide

/-- Art. 1:253v lid 3, 5 en 6: eindigt het gezamenlijk gezag of dat van de ouder, dan krijgt de ander het niet alleen en komt er geen voogd voordat de ouder zonder gezag een kans kreeg om het te vragen. -/
@[artikel "1:253v" 3, artikel "1:253v" 5, artikel "1:253v" 6]
def art1_253v_magBeslissen (andereOuderEr gelegenheidGeboden : Bool) : Bool := !andereOuderEr || gelegenheidGeboden

/-- **De ouder zonder gezag moet eerst worden gehoord voordat de partner alleen verdergaat.** Is er geen andere ouder, dan hoeft er niet te worden gewacht. -/
theorem art1_253v_gelegenheid (g : Bool) : art1_253v_magBeslissen true g = g ∧ art1_253v_magBeslissen false g = true := by cases g <;> decide

/-- Art. 1:253v lid 4: heeft de rechtbank na het einde van het gezamenlijk gezag de ander met de voogdij belast, dan kan zij "te allen tijde wegens wijziging van omstandigheden op verzoek van de ouders of van één van hen in het belang van het kind" een ouder of
beide ouders met het gezag belasten. -/
@[artikel "1:253v" 4]
def art1_253v_lid4_kan (anderKreegVoogdij doorOuder omstandighedenGewijzigd belangKind : Bool) : Bool := anderKreegVoogdij && doorOuder && omstandighedenGewijzigd && belangKind

/-- **Tegen een stiefouder die voogd werd, helpt het niet dat de rechter destijds onjuiste gegevens had.** Bij art. 1:253h, 1:253n en 1:253o is dat wel een grond; lid 4 noemt alleen gewijzigde omstandigheden. -/
theorem art1_253v_lid4_onjuisteGegevens (v o b : Bool) : art1_253v_lid4_kan v o false b = false ∧ wijzigingsgrond false true = true ∧ art1_253v_lid4_kan true true true true = true ∧
    art1_253v_lid4_kan true false true b = false ∧ art1_253v_lid4_kan true true true false = false := by cases v <;> cases o <;> cases b <;> decide

/-- Art. 1:253w: de eerste dag waarop de ander na het einde van het gezamenlijk gezag niet meer onderhoudsplichtig is. Na een beslissing van de rechter of het overlijden van de ouder duurt de plicht even lang voort als het gezag heeft geduurd, of langer als de
rechter dat in bijzondere omstandigheden op verzoek van de ouder of de ander bepaalt, maar "uiterlijk" tot het kind 21 is (`kind21`: de 21ste verjaardag). Eindigde het gezag door de meerderjarigheid, dan tot 21. -/
@[artikel "1:253w"]
def art1_253w_onderhoudTot (gezagVanaf gezagTot : Dag) (kind21 : Dag) (doorMeerderjarigheid : Bool) (rechterTot : Option Dag := none) : Dag :=
  if doorMeerderjarigheid then kind21 else min kind21 (max (gezagTot + (gezagTot - gezagVanaf)) (rechterTot.getD 0))

/-- Hoe het gezamenlijk gezag van de ouder en de ander is geëindigd. -/
@[artikel "1:253w"]
structure Stiefgezagseinde where
  op : Dag
  doorMeerderjarigheid : Bool
  /-- De langere termijn die de rechter bepaalde: de eerste dag zonder plicht. -/
  rechterTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:253w, eerste tot en met vierde zin: is de ander op deze dag onderhoudsplichtig jegens het kind? Tijdens het gezamenlijk gezag altijd, en daarna zo lang als `art1_253w_onderhoudTot` zegt, maar nooit vanaf de 21ste verjaardag. -/
@[artikel "1:253w"]
def art1_253w_plichtig (gezagVanaf kind21 : Dag) (einde : Option Stiefgezagseinde) (op : Dag) : Bool :=
  decide (gezagVanaf ≤ op) && decide (op < kind21) && match einde with
    | none => true
    | some e => decide (op < e.op) || decide (op < art1_253w_onderhoudTot gezagVanaf e.op kind21 e.doorMeerderjarigheid e.rechterTot)

/-- **Wie samen met de moeder het gezag heeft, betaalt mee zolang dat duurt; werd het kind onder dat gezag achttien, dan tot de dag voor zijn 21ste verjaardag.** -/
theorem art1_253w_eenentwintig (v k e : Dag) (h : v < k) (x : Option Stiefgezagseinde) : art1_253w_plichtig v k none v = true ∧ art1_253w_plichtig v k (some ⟨e, true, none⟩) (k - 1) = true ∧ art1_253w_plichtig v k x k = false := by
  have h1 : v ≤ k - 1 := Nat.le_sub_one_of_lt h
  have h2 : k - 1 < k := Nat.sub_one_lt_of_lt h
  simp [art1_253w_plichtig, art1_253w_onderhoudTot, h, h1, h2]

/-- **Wie als stiefouder twee jaar gezag had, betaalt na de breuk nog twee jaar.** Voor een ouder hangt het niet van het gezag af: `art1_253w_vader` in `GezagKoppelingen.lean`. -/
theorem art1_253w_spiegel (v d k : Nat) (h : v + 2 * d ≤ k) : art1_253w_onderhoudTot v (v + d) k false = v + 2 * d := by
  have hulp (k v d : Nat) (h : v + 2 * d ≤ k) : min k (max (v + d + (v + d - v)) 0) = v + 2 * d := by omega
  exact hulp k v d h

/-- De plicht eindigt nooit na de 21ste verjaardag. -/
theorem art1_253w_grens (v t k : Dag) (m : Bool) (r : Option Dag) : art1_253w_onderhoudTot v t k m r ≤ k := by
  unfold art1_253w_onderhoudTot; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

vereist Jeugdwet art "1.1" voor UitvalVerzoeker omdat "art. 1:253q lid 4: de gecertificeerde instelling"

end Wetgeving.BurgerlijkWetboek
