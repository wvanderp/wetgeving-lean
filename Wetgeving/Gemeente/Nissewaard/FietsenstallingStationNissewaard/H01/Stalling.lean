import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluit fietsenstalling en stallingverbod bus- en metrostation Spijkenisse Centrum (CVDR746224/1)

Besluit van het college van 28 oktober 2025 op grond van APV 5:12 (Gemeenteblad 2025, 474389, 5 november 2025). De overtreding rekent
`APVNissewaard2020.H5.art5_12_overtreding` uit. De grenzen staan alleen op de kaart van bijlage 1.
-/

namespace Wetgeving.FietsenstallingStationNissewaard

/-- Art. 2: de twee tijdelijke fietsenstallingen, waar een fiets of bromfiets niet te lang mag staan. -/
@[artikel "2"]
def art2_stallingen : List String :=
  ["stalling Schepenpad", "stalling hoek Groenwoudlaan en Ruwaard van Puttenweg"]

/-- Art. 2: "langer dan dertig dagen onafgebroken". -/
@[artikel "2"]
def art2_maxDagen : Nat := 30

/-- Art. 3: het gebied waar een fiets of bromfiets niet onbeheerd mag staan. -/
@[artikel "3"]
def art3_gebied : String := "bus- en metrostation Spijkenisse Centrum en directe omgeving"

/-- Art. 3 naar de letter: in het gebied is het verboden "fietsen of bromfietsen onbeheerd te laten staan". Anders dan APV 5:12 lid 1 maakt
de tekst geen uitzondering voor plaatsen die voor fietsen zijn bestemd. -/
@[artikel "3"]
def art3_letterlijkVerboden (locatie : String) (onbeheerd : Bool) : Bool := locatie == art3_gebied && onbeheerd

/-- Art. 4: in werking op de dag na uitgifte van het gemeenteblad van 5 november 2025, zonder einddatum. -/
@[artikel "4"]
def art4_looptijd : Looptijd := ⟨⟨2025, 11, 6⟩, none⟩

end Wetgeving.FietsenstallingStationNissewaard
