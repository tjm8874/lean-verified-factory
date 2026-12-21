package billing

func Reserve(units uint64) uint64 { return units + 1 }

func Settle(units uint64) uint64 { return Reserve(Reserve(units)) }
