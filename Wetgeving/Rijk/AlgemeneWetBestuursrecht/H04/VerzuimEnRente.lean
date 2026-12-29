import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Geldschulden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Awb, afdeling 4.4.2 (art. 4:97–4:103): verzuim en wettelijke rente

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De module bepaalt of en over welke dagen rente verschuldigd is. De berekening staat in het Burgerlijk Wetboek (art. 6:119 en
6:120). De rentevoet komt uit een algemene maatregel van bestuur en is invoer.
-/

namespace Wetgeving.Awb

/-- Art. 4:97: de schuldenaar is op dag `nu` in verzuim: de termijn is voorbij en er is niet op tijd betaald. -/
@[artikel "4:97"]
def art4_97_inVerzuim (laatsteDag : Dag) (betaald : Option Dag) (nu : Dag) : Bool :=
  decide (laatsteDag < nu) && !betaald.any (· ≤ laatsteDag)

/-- Een tijdvak waarover rente loopt: eerste dag en, als er al is betaald, laatste dag. -/
structure Rentetijdvak where
  van : Dag
  tot : Option Dag
  deriving DecidableEq, Repr

/-- Waardoor rente verschuldigd is. -/
inductive Rentegrond where
  /-- Art. 4:98 lid 1: verzuim, na de laatste betaaldag. -/
  | verzuim (laatsteDag : Dag)
  /-- Art. 4:100: het bestuursorgaan stelde zijn eigen betaling niet tijdig vast. `uitersteBeschikking` is de laatste
  dag van de beslistermijn. -/
  | teLateBeschikking (uitersteBeschikking : Dag)
  /-- Art. 4:101: uitstel, of schorsing door de rechter, vanaf deze dag. `andersBepaald`: bij het uitstel of de
  schorsing is rente uitgesloten. -/
  | uitstelOfSchorsing (van tot : Dag) (andersBepaald : Bool)
  /-- Art. 4:102 lid 1: te veel betaald aan het bestuursorgaan, op deze dag, volgens een beschikking die later is
  gewijzigd of vernietigd. -/
  | teVeelBetaald (betaald : Dag)
  /-- Art. 4:102 lid 2: een afwijzing werd in bezwaar of beroep alsnog een toekenning. -/
  | alsnogToegekend (uitersteBeschikking : Dag)
  deriving DecidableEq, Repr

/-- Art. 4:100 en 4:102 lid 2: de dag waarop het bestuursorgaan in verzuim zou zijn geweest als het op de laatste dag
had beslist: na de zes weken van art. 4:87, gerekend vanaf die laatste dag. Dat gaat ervan uit dat de beschikking
dezelfde dag is bekendgemaakt. -/
@[artikel "4:100", artikel "4:102" 2]
def art4_100_verzuimVanaf (uitersteBeschikking : Dag) : Option Dag :=
  (AlgemeneTermijnenwet.einddag uitersteBeschikking (.weken 6)).map (· + 1)

/-- Art. 4:98 lid 1 en 4:100–4:102: het tijdvak waarover rente verschuldigd is. `voldaan` is de dag van (terug)betaling.
-/
@[artikel "4:98" 1, artikel "4:100", artikel "4:101", artikel "4:102" 1, artikel "4:102" 2]
def Rentegrond.tijdvak (voldaan : Option Dag) : Rentegrond → Option Rentetijdvak
  | .verzuim laatste => some ⟨laatste + 1, voldaan⟩
  | .teLateBeschikking d | .alsnogToegekend d => (art4_100_verzuimVanaf d).map (⟨·, voldaan⟩)
  | .uitstelOfSchorsing van tot anders => if anders then none else some ⟨van, some tot⟩
  | .teVeelBetaald betaald => some ⟨betaald, voldaan⟩

/-- Wie rente moet betalen. -/
@[artikel "4:98", artikel "4:100", artikel "4:101", artikel "4:102"]
def Rentegrond.schuldenaar (s : Schuldenaar) : Rentegrond → Schuldenaar
  | .verzuim _ | .uitstelOfSchorsing .. => s
  | .teLateBeschikking _ | .teVeelBetaald _ | .alsnogToegekend _ => .bestuursorgaan

/-- Art. 4:102 lid 4: het artikel geldt ook als het bestuursorgaan de beschikking zelf met terugwerkende kracht wijzigt
of intrekt, buiten bezwaar en beroep om. -/
@[artikel "4:102" 4]
inductive Art4_102_Aanleiding where
  | bezwaarOfBeroep | wijzigingMetTerugwerkendeKracht
  /-- Een wijziging die alleen voor de toekomst werkt. -/
  | wijzigingVoorDeToekomst
  deriving DecidableEq, Repr

@[artikel "4:102" 1, artikel "4:102" 2, artikel "4:102" 4]
def Art4_102_Aanleiding.geeftRecht : Art4_102_Aanleiding → Bool
  | .bezwaarOfBeroep | .wijzigingMetTerugwerkendeKracht => true
  | .wijzigingVoorDeToekomst => false

/-- Art. 4:98 lid 2: het bedrag in euro waaronder geen rente verschuldigd is. -/
@[artikel "4:98" 2]
def art4_98_lid2_drempel : Schuldenaar → Nat
  | .bestuursorgaan => 10
  | .wederpartij => 20

/-- Art. 4:98 lid 2, 4:102 lid 3 en 4:103: de verschuldigde rente, als art. 6:119 BW op `berekend` uitkomt. `berekend`
is het bedrag bij de enige of laatste betaling. `eigenFout`: de belanghebbende gaf onjuiste of onvolledige gegevens; dat
telt alleen bij rente op grond van art. 4:102. `andereRegeling`: een wet regelt verzuim en gevolgen anders. -/
@[artikel "4:98" 2, artikel "4:102" 3, artikel "4:103"]
def verschuldigdeRente (g : Rentegrond) (s : Schuldenaar) (berekend : Nat) (eigenFout andereRegeling : Bool) : Nat :=
  let foutTelt := match g with
    | .teVeelBetaald _ | .alsnogToegekend _ => eigenFout
    | _ => false
  if andereRegeling || foutTelt || decide (berekend < art4_98_lid2_drempel (g.schuldenaar s)) then 0 else berekend

/-- Bij € 15 rente betaalt de burger niets en het bestuursorgaan wel. -/
example : verschuldigdeRente (.verzuim 0) .wederpartij 15 false false = 0 ∧
    verschuldigdeRente (.verzuim 0) .bestuursorgaan 15 false false = 15 := by decide

/-- Art. 4:98 lid 1: de rente op de dag van betaling, "overeenkomstig de artikelen 119, eerste en tweede lid, en 120, eerste lid, van Boek 6 van het Burgerlijk
Wetboek", in hele euro's. De dag van betaling telt mee. -/
@[artikel "4:98" 1]
def Rentegrond.berekendeRente (besluiten : List BurgerlijkWetboek.Rentebesluit) (hoofdsom : Nat) (voldaan : Dag) (g : Rentegrond) : Nat :=
  match g.tijdvak (some voldaan) with
  | none => 0
  | some t => BurgerlijkWetboek.art6_119_rente (BurgerlijkWetboek.art6_120_voet besluiten) hoofdsom t.van (t.tot.getD voldaan + 1)

/-- **Wie een schuld van € 400 een jaar te laat betaalt, is bij een voet van 4% niets extra kwijt; de overheid betaalt in hetzelfde geval € 16.** Bij € 1.000 en twee
jaar is het voor de burger € 81, met rente over de rente. De voet van 4% is verzonnen. -/
theorem art4_98_drempelInDePraktijk : let voet : List BurgerlijkWetboek.Rentebesluit := [⟨0, 400⟩]; let g : Rentegrond := .verzuim (Datum.nr ⟨2025, 2, 28⟩)
    let rente := fun s h op => verschuldigdeRente g s (g.berekendeRente voet h op) false false
    rente .wederpartij 400 (Datum.nr ⟨2026, 2, 28⟩) = 0 ∧ rente .bestuursorgaan 400 (Datum.nr ⟨2026, 2, 28⟩) = 16 ∧
    rente .wederpartij 1000 (Datum.nr ⟨2027, 2, 28⟩) = 81 := by decide +kernel

/-- Art. 4:98 lid 3: verandert na het verzuim de koers, dan is art. 6:125 BW van overeenkomstige toepassing: vergoeding van koersverlies naast de rente. -/
@[artikel "4:98" 3]
def art4_98_lid3_koersverlies (inVerzuim koersGewijzigd : Bool) (b : BurgerlijkWetboek.Betaalplaats) : Bool :=
  inVerzuim && BurgerlijkWetboek.art6_125_koersverlies koersGewijzigd b

/-- **Bij een gewone Nederlandse aanslag speelt de koers nooit een rol.** -/
theorem art4_98_lid3_binnenland (v k : Bool) : art4_98_lid3_koersverlies v k ⟨true, true, true⟩ = false ∧
    art4_98_lid3_koersverlies true true ⟨false, true, true⟩ = true := by cases v <;> cases k <;> decide

/-- Bij een te late beschikking (art. 4:100) staat de eigen fout niet in de tekst. Art. 4:102 lid 3 is hier gelezen
als een uitzondering voor de gevallen van dat artikel; een ruimere lezing past haar ook op art. 4:100 toe, omdat lid 3
zelf geen beperking noemt. -/
theorem art4_100_eigenFoutTeltNiet (d : Dag) (s : Schuldenaar) (b : Nat) (h : 10 ≤ b) :
    verschuldigdeRente (.teLateBeschikking d) s b true false = b := by
  simp only [verschuldigdeRente, Rentegrond.schuldenaar, art4_98_lid2_drempel]
  have : ¬ b < 10 := Nat.not_lt.2 h
  simp [this]

/-- Art. 4:99: het bestuursorgaan stelt het rentebedrag bij beschikking vast, ook als het zelf de schuldenaar is. -/
@[artikel "4:99"]
def art4_99_beschikkingNodig (rente : Nat) : Bool := decide (0 < rente)

end Wetgeving.Awb
