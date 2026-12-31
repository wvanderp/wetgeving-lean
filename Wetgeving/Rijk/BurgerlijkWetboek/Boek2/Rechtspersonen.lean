import Basis.Verwijzing
/-!
# Burgerlijk Wetboek Boek 2: vereniging, stichting en statuten

Bron: BWBR0003045, toestand 1 juli 2026 (`BWBR0003045_2026-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Nodig voor APV 5:13 lid 3 onder c: "in de gemeente Nissewaard gevestigde verenigingen en
stichtingen, die krachtens statuten en activiteiten een doel nastreven dat van algemeen belang
is". De vestiging lezen we als de statutaire zetel (2:27 lid 4 onder a, 2:286 lid 4 onder d).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De inhoud van statuten, voor zover de wet die voorschrijft. `none`: niet geregeld. -/
structure Statuten where
  naam : Option String
  /-- De gemeente in Nederland waar de rechtspersoon haar zetel heeft. -/
  zetel : Option String
  doel : Option String
  /-- 2:27 lid 4 onder c: verplichtingen van de leden, of hoe die worden opgelegd. -/
  verplichtingenLeden : Bool := false
  /-- 2:27 lid 4 onder d. -/
  bijeenroepingAlgemeneVergadering : Bool := false
  /-- 2:27 lid 4 onder e, 2:286 lid 4 onder c. -/
  benoemingEnOntslagBestuurders : Bool := false
  /-- 2:27 lid 4 onder f, 2:286 lid 4 onder e. -/
  bestemmingSaldo : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:27 lid 4: de verplichte inhoud van de statuten van een notarieel opgerichte
vereniging. -/
@[artikel "2:27" 4]
def art2_27_lid4_volledig (s : Statuten) : Bool :=
  s.naam.isSome && s.zetel.isSome && s.doel.isSome && s.verplichtingenLeden &&
    s.bijeenroepingAlgemeneVergadering && s.benoemingEnOntslagBestuurders && s.bestemmingSaldo

/-- Art. 2:286 lid 4: de verplichte inhoud van de statuten van een stichting. Dat het woord
"stichting" deel is van de naam, is invoer. -/
@[artikel "2:286" 4]
def art2_286_lid4_volledig (s : Statuten) (woordStichtingInNaam : Bool) : Bool :=
  s.naam.isSome && woordStichtingInNaam && s.doel.isSome && s.benoemingEnOntslagBestuurders &&
    s.zetel.isSome && s.bestemmingSaldo

/-- De feiten over een organisatie. -/
structure Organisatie where
  heeftLeden : Bool
  /-- Opgericht bij meerzijdige rechtshandeling (2:26 lid 2). -/
  meerzijdigOpgericht : Bool := false
  /-- Opgericht door een rechtshandeling (2:285 lid 1), bij notariële akte (2:27, 2:286). -/
  notarieleAkte : Bool := false
  /-- Een daartoe bestemd vermogen (2:285 lid 1). -/
  bestemdVermogen : Bool := false
  /-- Een doel van een coöperatie of onderlinge (2:53 lid 1 of 2); dan geen vereniging. -/
  doelVanCooperatieOfOnderlinge : Bool := false
  /-- `none`: geen (schriftelijke) statuten; het doel van een informele vereniging hoeft niet
  op schrift te staan. -/
  statuten : Option Statuten := none
  /-- Het doel, ook als er geen statuten zijn. -/
  bepaaldDoel : Bool := true
  woordStichtingInNaam : Bool := false
  /-- De gemeente waar de notaris bij het passeren van de akte zijn standplaats had (art. 2:287). -/
  standplaatsNotaris : Option String := none
  deriving DecidableEq, Repr

/-- Art. 2:26 lid 1 en 2: vereniging. Een notariële akte is niet vereist (vgl. 2:28, 2:30). -/
@[artikel "2:26" 1, artikel "2:26" 2]
def art2_26_vereniging (o : Organisatie) : Bool :=
  o.heeftLeden && o.bepaaldDoel && !o.doelVanCooperatieOfOnderlinge && o.meerzijdigOpgericht

/-- Art. 2:27 lid 1, 3 en 4: statuten in een notariële akte, met de voorgeschreven inhoud. De taal van de akte en de
schriftelijke volmacht (lid 2) toetst `art2_28_statutenInAkte`. -/
@[artikel "2:27" 1, artikel "2:27" 3, artikel "2:27" 4]
def art2_27_statutenInAkte (o : Organisatie) : Bool :=
  o.notarieleAkte && o.statuten.any art2_27_lid4_volledig

/-- Art. 2:30 lid 1: de vereniging heeft volledige rechtsbevoegdheid: haar statuten zijn "opgenomen in een notariële akte". Dat er iets aan
de inhoud ontbreekt, doet daar niet aan af; de rechtbank kan haar dan ontbinden (art. 2:21 lid 1 onder b). -/
@[artikel "2:30" 1]
def art2_30_volledigRechtsbevoegd (o : Organisatie) : Bool := o.notarieleAkte && o.statuten.isSome

/-- **Een vergeten bepaling in de akte kost een vereniging haar rechtsbevoegdheid niet.** Zonder akte heeft zij die niet, hoe volledig
de statuten ook zijn. -/
theorem art2_30_gebrekkigeStatuten (o : Organisatie) (s : Statuten) :
    let zonderSaldo : Organisatie := { o with notarieleAkte := true, statuten := some { s with bestemmingSaldo := false } }
    art2_30_volledigRechtsbevoegd zonderSaldo = true ∧ art2_27_statutenInAkte zonderSaldo = false ∧
    art2_30_volledigRechtsbevoegd { o with notarieleAkte := false } = false := by
  simp [art2_30_volledigRechtsbevoegd, art2_27_statutenInAkte, art2_27_lid4_volledig]

/-- Art. 2:285 lid 1 met 2:286 lid 1: stichting: zonder leden, met "een daartoe bestemd vermogen" en "een in de statuten vermeld doel", bij notariële akte. Ontbreekt er iets anders in de statuten, dan bestaat zij wel; de rechtbank kan haar dan ontbinden
(art. 2:21 lid 1 onder b). -/
@[artikel "2:285" 1]
def art2_285_stichting (o : Organisatie) : Bool :=
  !o.heeftLeden && o.bestemdVermogen && o.notarieleAkte && o.statuten.any (·.doel.isSome)

/-- Art. 2:286 lid 4: de statuten van deze organisatie houden alles in wat bij een stichting moet. -/
@[artikel "2:286" 4]
def art2_286_statutenInOrde (o : Organisatie) : Bool := o.statuten.any (art2_286_lid4_volledig · o.woordStichtingInNaam)

/-- **Een stichting waarvan de notaris de zetel of het woord "stichting" vergat, is toch een stichting**; haar statuten zijn alleen niet in orde. Zonder doel is er geen stichting. -/
theorem art2_285_gebrekkigeStatuten (s : Statuten) (d : String) : let o : Organisatie := { heeftLeden := false, bestemdVermogen := true, notarieleAkte := true, statuten := some { s with doel := some d, zetel := none } }
    art2_285_stichting o = true ∧ art2_286_statutenInOrde o = false ∧ art2_286_statutenInOrde { o with statuten := some { s with doel := some d }, woordStichtingInNaam := false } = false ∧
    art2_286_statutenInOrde { o with statuten := none } = false ∧ art2_285_stichting { o with statuten := some { s with doel := none } } = false ∧ art2_285_stichting { o with notarieleAkte := false } = false := by
  simp [art2_285_stichting, art2_286_statutenInOrde, art2_286_lid4_volledig]

/-- Art. 2:287 bij een stichting: de zetel uit de statuten, of anders de standplaats van de notaris. Bij een vereniging alleen die uit de statuten. -/
@[artikel "2:287"]
def Organisatie.zetel (o : Organisatie) : Option String := (o.statuten.bind (·.zetel)).or (if art2_285_stichting o then o.standplaatsNotaris else none)

/-- Een organisatie is niet tegelijk vereniging en stichting (leden). -/
theorem vereniging_geenStichting (o : Organisatie) (h : art2_26_vereniging o = true) :
    art2_285_stichting o = false := by
  simp_all [art2_26_vereniging, art2_285_stichting]

/-- **Koppelpunt APV 5:13 lid 3 onder c**: vereniging of stichting met statutaire zetel in
`gemeente` en een statutair doel van algemeen belang. Lezing: noemen de statuten van een stichting geen zetel, dan telt die van art. 2:287. Dat oordeel over de doelomschrijving
(`algemeenBelang`) is een open norm; de activiteiten beoordeelt de APV apart. -/
def statutairAlgemeenBelangIn (gemeente : String) (algemeenBelang : String → Bool)
    (o : Organisatie) : Bool :=
  (art2_26_vereniging o || art2_285_stichting o) &&
    o.zetel == some gemeente && o.statuten.any (fun s => s.doel.any algemeenBelang)

/-- **Vergat de notaris in Spijkenisse de zetel, dan hoort de stichting toch bij Nissewaard**, want daar had hij zijn standplaats. Een vereniging heeft die uitweg niet. -/
theorem statutairAlgemeenBelang_zonderZetel : let s : Statuten := { naam := some "Stichting X", zetel := none, doel := some "hulp" }
    let o : Organisatie := { heeftLeden := false, bestemdVermogen := true, notarieleAkte := true, woordStichtingInNaam := true, statuten := some s, standplaatsNotaris := some "Nissewaard" }
    statutairAlgemeenBelangIn "Nissewaard" (fun _ => true) o = true ∧ statutairAlgemeenBelangIn "Rotterdam" (fun _ => true) o = false ∧ statutairAlgemeenBelangIn "Nissewaard" (fun _ => true) { o with heeftLeden := true, meerzijdigOpgericht := true } = false := by decide

/-- Een informele vereniging zonder statuten kan nooit onder APV 5:13 lid 3 onder c vallen. -/
theorem zonderStatuten_geenVrijstelling (g : String) (b : String → Bool) (o : Organisatie)
    (h : o.statuten = none) : statutairAlgemeenBelangIn g b o = false := by
  simp [statutairAlgemeenBelangIn, h]

def voorbeeldStichting : Organisatie :=
  { heeftLeden := false, notarieleAkte := true, bestemdVermogen := true,
    woordStichtingInNaam := true,
    statuten := some
      { naam := some "Stichting Voorbeeld", zetel := some "Nissewaard",
        doel := some "hulp aan ouderen", benoemingEnOntslagBestuurders := true,
        bestemmingSaldo := true } }

example : art2_285_stichting voorbeeldStichting = true ∧
    statutairAlgemeenBelangIn "Nissewaard" (fun _ => true) voorbeeldStichting = true ∧
    statutairAlgemeenBelangIn "Rotterdam" (fun _ => true) voorbeeldStichting = false := by decide

/-- **Staat er geen doel in de statuten, dan is er ook geen statutair doel van algemeen belang.** -/
theorem zonderDoel_geenAlgemeenBelang (g : String) (b : String → Bool) (o : Organisatie) (s : Statuten) (h : o.statuten = some s)
    (hd : s.doel = none) : statutairAlgemeenBelangIn g b o = false := by
  simp [statutairAlgemeenBelangIn, h, hd]

/-- **Een notariële akte zonder statuten maakt geen vereniging of stichting met volledige rechtsbevoegdheid.** -/
theorem art2_27_en_285_zonderStatuten (o : Organisatie) (h : o.statuten = none) : art2_27_statutenInAkte o = false ∧ art2_285_stichting o = false := by
  simp [art2_27_statutenInAkte, art2_285_stichting, h]

end Wetgeving.BurgerlijkWetboek
