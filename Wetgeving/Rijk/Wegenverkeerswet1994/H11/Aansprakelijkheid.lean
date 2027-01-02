import Basis.Verwijzing

/-!
# Wegenverkeerswet 1994, art. 181 en 182: straf voor de eigenaar of houder

Bron: BWBR0006622, toestand 1 september 2026. <https://wetten.overheid.nl/BWBR0006622/2026-09-01>

Is de bestuurder bij de ontdekking van een overtreding onbekend gebleven, dan kan de eigenaar of houder
van het motorrijtuig (art. 181) of van de aanhangwagen (art. 182) worden gestraft, tenzij hij tijdig zegt
wie reed. Art. 154 lid 2 Gemeentewet past dit toe op gemeentelijke parkeerovertredingen. Sinds 1 september 2026 zegt lid 5 van beide
artikelen dat de eigenaar daarvoor gegevens over de bestuurder mag verwerken (Stb. 2026, 154).
-/

namespace Wetgeving.Wegenverkeerswet1994

/-- Het voertuig waarvan de verdachte eigenaar of houder is. -/
@[artikel "181", artikel "182"]
inductive Aansprakelijkheidsvoertuig where
  /-- Art. 181. -/
  | motorrijtuig
  /-- Art. 182: de aanhangwagen achter een motorrijtuig; `kentekenVereist`: voor de aanhangwagen is een
  kenteken vereist. -/
  | aanhangwagen (kentekenVereist : Bool)
  deriving DecidableEq, Repr

/-- Wiens naam en volledige adres de eigenaar of houder bekendmaakt. -/
@[artikel "181", artikel "182"]
inductive Bekendgemaakt where
  | bestuurder
  /-- De eigenaar of houder van het motorrijtuig dat de aanhangwagen voortbewoog (alleen art. 182). -/
  | eigenaarTrekkendMotorrijtuig
  deriving DecidableEq, Repr

/-- Wanneer hij dat doet (lid 2 onder a en lid 3 onder a–c). -/
@[artikel "181", artikel "182"]
inductive Moment where
  /-- Lid 2 onder a: vóór het uitvaardigen van de strafbeschikking. -/
  | voorStrafbeschikking
  /-- Lid 3 onder a: binnen twee weken nadat een persoon van art. 159 hem daartoe in de gelegenheid
  stelde. -/
  | binnenTweeWekenNaGelegenheid
  /-- Lid 3 onder a: bij het instellen van verzet tegen de strafbeschikking. -/
  | bijVerzet
  /-- Lid 3 onder b: uiterlijk de dag vóór de terechtzitting, schriftelijk aan het openbaar ministerie,
  met vermelding van de zaak en de dag van de zitting. -/
  | schriftelijkVoorZitting
  /-- Lid 3 onder c: op de zitting, dadelijk na de ondervraging van art. 273 lid 1 Sv. -/
  | opZitting
  /-- Elk ander moment. -/
  | anders
  deriving DecidableEq, Repr

/-- Hoe het feit wordt afgedaan. -/
@[artikel "181", artikel "182"]
inductive Afdoening where
  /-- Lid 2. -/
  | strafbeschikking
  /-- Lid 3. -/
  | berechting
  deriving DecidableEq, Repr

/-- Lid 2 en 3: de bekendmaking is op tijd voor deze afdoening. -/
@[artikel "181", artikel "182"]
def Moment.opTijd : Afdoening → Moment → Bool
  | .strafbeschikking, m => m == .voorStrafbeschikking
  | .berechting, m =>
      [.binnenTweeWekenNaGelegenheid, .bijVerzet, .schriftelijkVoorZitting, .opZitting].contains m

/-- Art. 181 lid 2–3 en 182 lid 2–3: bij een motorrijtuig telt alleen de naam van de bestuurder, bij een
aanhangwagen ook die van de eigenaar of houder van het trekkende motorrijtuig. -/
@[artikel "181", artikel "182"]
def Aansprakelijkheidsvoertuig.naamVolstaat : Aansprakelijkheidsvoertuig → Bekendgemaakt → Bool
  | .motorrijtuig, .bestuurder => true
  | .motorrijtuig, .eigenaarTrekkendMotorrijtuig => false
  | .aanhangwagen _, _ => true

/-- Een overtreding waarvoor de eigenaar of houder wordt aangesproken. -/
@[artikel "181", artikel "182"]
structure Eigenaarzaak where
  voertuig : Aansprakelijkheidsvoertuig
  /-- Lid 1: een bij of krachtens deze wet als overtreding strafbaar gesteld feit. -/
  strafbareOvertreding : Bool
  /-- Lid 1: de bestuurder is bij de ontdekking onbekend gebleven. -/
  bestuurderOnbekend : Bool
  /-- Art. 181 lid 1: hij is al naast de bestuurder voor dat feit aansprakelijk. -/
  alNaastBestuurderAansprakelijk : Bool := false
  bekendmaking : Option (Bekendgemaakt × Moment) := none
  /-- Lid 2 onder b en lid 3 onder d: hij heeft niet kunnen vaststellen wie het was en daarvan kan hem
  redelijkerwijs geen verwijt worden gemaakt. -/
  nietVastTeStellenZonderVerwijt : Bool := false
  deriving DecidableEq, Repr

/-- Lid 2 en 3: de eigenaar of houder gaat bij deze afdoening vrijuit. -/
@[artikel "181", artikel "182"]
def Eigenaarzaak.vrijuit (z : Eigenaarzaak) (a : Afdoening) : Bool :=
  z.nietVastTeStellenZonderVerwijt ||
    z.bekendmaking.any fun (wie, wanneer) => z.voertuig.naamVolstaat wie && wanneer.opTijd a

/-- Lid 1: het artikel is op het voertuig en het feit van toepassing. -/
@[artikel "181" 1, artikel "182" 1]
def Eigenaarzaak.lid1 (z : Eigenaarzaak) : Bool :=
  z.strafbareOvertreding && z.bestuurderOnbekend &&
    match z.voertuig with
    | .motorrijtuig => !z.alNaastBestuurderAansprakelijk
    | .aanhangwagen kenteken => kenteken

/-- **Koppelpunt art. 154 lid 2 Gemeentewet.** Art. 181 en 182: de straf kan aan de eigenaar of houder
worden opgelegd. -/
@[artikel "181", artikel "182"]
def art181_182_strafbaar (z : Eigenaarzaak) (a : Afdoening) : Bool := z.lid1 && !z.vrijuit a

/-- Is de bestuurder bekend, dan geldt de regel nooit. -/
theorem art181_182_bestuurderBekend (z : Eigenaarzaak) (a : Afdoening)
    (h : z.bestuurderOnbekend = false) : art181_182_strafbaar z a = false := by
  simp [art181_182_strafbaar, Eigenaarzaak.lid1, h]

/-- Wie pas op de zitting de bestuurder noemt, gaat vrijuit. De naam van de eigenaar van het trekkende
motorrijtuig helpt alleen de eigenaar van een aanhangwagen. -/
example :
    let z : Eigenaarzaak :=
      { voertuig := .motorrijtuig, strafbareOvertreding := true, bestuurderOnbekend := true }
    art181_182_strafbaar z .berechting = true ∧
    art181_182_strafbaar { z with bekendmaking := some (.bestuurder, .opZitting) } .berechting = false ∧
    art181_182_strafbaar { z with bekendmaking := some (.eigenaarTrekkendMotorrijtuig, .opZitting) }
      .berechting = true ∧
    art181_182_strafbaar { z with
      voertuig := .aanhangwagen true
      bekendmaking := some (.eigenaarTrekkendMotorrijtuig, .opZitting) } .berechting = false := by
  decide

/-- Art. 181 lid 5 en 182 lid 5: van wie de eigenaar of houder strafrechtelijke persoonsgegevens mag verwerken: de bestuurder, of de
eigenaar of houder van het (trekkende) motorrijtuig. `none`: iemand anders. Het moet noodzakelijk zijn voor de uitvoering van het
artikel of voor het verhaal van de straf op de bestuurder. -/
@[artikel "181" 5, artikel "182" 5]
def art181_182_lid5_magVerwerken (over : Option Bekendgemaakt) (nodigVoorArtikel nodigVoorVerhaal : Bool) : Bool :=
  over.isSome && (nodigVoorArtikel || nodigVoorVerhaal)

vereist UitvoeringswetAVG art "31" voor art181_182_lid5_magVerwerken omdat "paragraaf 3.2: persoonsgegevens van strafrechtelijke aard"

/-- **Een naam noemen mag altijd als hij daarmee vrijuit gaat.** Gaat de eigenaar vrijuit door een bekendmaking, dan ging die over
iemand van wie hij de gegevens daarvoor mag verwerken. Gegevens over een ander, zoals een bijrijder, vallen er niet onder. -/
theorem art181_182_lid5_dekt (z : Eigenaarzaak) (a : Afdoening) (h : z.vrijuit a = true)
    (hv : z.nietVastTeStellenZonderVerwijt = false) :
    (∃ b, z.bekendmaking = some b ∧ z.voertuig.naamVolstaat b.1 = true ∧
      art181_182_lid5_magVerwerken (some b.1) true false = true) ∧ art181_182_lid5_magVerwerken none true true = false := by
  refine ⟨?_, rfl⟩
  cases hb : z.bekendmaking with
  | none => simp [Eigenaarzaak.vrijuit, hv, hb] at h
  | some b => exact ⟨b, rfl, by simp_all [Eigenaarzaak.vrijuit], rfl⟩

end Wetgeving.Wegenverkeerswet1994
